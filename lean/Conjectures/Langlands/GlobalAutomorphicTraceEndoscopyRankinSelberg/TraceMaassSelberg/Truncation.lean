
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp


/-! A finite core with finitely many rays. One point at each height on each
ray means that the constant term there is evaluation (the stable range).
Height is measured from the beginning of that range. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open scoped InnerProductSpace ComplexConjugate
open Sum

abbrev Domain (C I : Type) := C ⊕ (I × ℕ)
abbrev L2 (C I : Type) := lp (fun _ : Domain C I => ℂ) 2
variable {C I : Type}

def height : Domain C I → ℕ
  | inl _ => 0
  | inr p => p.2

def constantTerm (φ : Domain C I → ℂ) : Domain C I → ℂ
  | inl _ => 0
  | inr p => φ (inr p)

def arthur (T : ℕ) (φ : Domain C I → ℂ) (x : Domain C I) : ℂ :=
  φ x - if T < height x then constantTerm φ x else 0

theorem cut (T : ℕ) (φ : Domain C I → ℂ) (x : Domain C I) :
    arthur T φ x = if height x ≤ T then φ x else 0 := by
  cases x with
  | inl c => simp [arthur, height]
  | inr p => simp only [arthur, constantTerm]; split_ifs <;> first | omega | simp

theorem cusp_fixed (T : ℕ) {φ : Domain C I → ℂ} (h : constantTerm φ = 0) :
    arthur T φ = φ := by funext x; simp [arthur, h]

theorem cut_twice (T : ℕ) (φ : Domain C I → ℂ) :
    arthur T (arthur T φ) = arthur T φ := by funext x; simp only [cut]; split <;> rfl

/-- Raw functions are measured with mass q⁻ⁿ on each ray. -/
def normalize (q : ℝ) (φ : Domain C I → ℂ) (x : Domain C I) : ℂ :=
  φ x / (Real.sqrt q : ℂ) ^ height x

def induce (q : ℝ) (φ : Domain C I → ℂ) (x : Domain C I) : ℂ :=
  (Real.sqrt q : ℂ) ^ height x * φ x

theorem normalize_induce {q : ℝ} (hq : 0 < q) (φ : Domain C I → ℂ) :
    normalize q (induce q φ) = φ := by
  funext x
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  simp [normalize, induce, hs]

theorem ray_isometry {q : ℝ} (hq : 0 < q) (φ ψ : Domain C I → ℂ) (x : Domain C I) :
    (q : ℂ)⁻¹ ^ height x * induce q φ x * conj (induce q ψ x) = φ x * conj (ψ x) := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : (Real.sqrt q : ℂ) ^ 2 = q := by exact_mod_cast Real.sq_sqrt hq.le
  simp only [induce, map_mul, map_pow, Complex.conj_ofReal]
  calc
    _ = ((q : ℂ)⁻¹ * (Real.sqrt q : ℂ) ^ 2) ^ height x * (φ x * conj (ψ x)) := by
      rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul]; ring
    _ = _ := by simp [h, hn]

theorem cut_scale (T : ℕ) (d φ : Domain C I → ℂ) :
    arthur T (fun x => d x * φ x) = fun x => d x * arthur T φ x := by
  funext x
  simp only [cut]
  split <;> simp

variable [Finite C] [Finite I]

theorem cut_finite (T : ℕ) (φ : Domain C I → ℂ) : Function.HasFiniteSupport (arthur T φ) := by
  let incl : C ⊕ (I × Fin (T+1)) → Domain C I :=
    Sum.map id (fun p => (p.1, p.2.val))
  apply (Set.finite_range incl).subset
  rintro (c | ⟨i,n⟩) h
  · exact ⟨inl c,rfl⟩
  · have hn : n ≤ T := by
      by_contra h'
      exact h (by simp [cut, height, h'])
    exact ⟨inr (i,⟨n,Nat.lt_succ_of_le hn⟩), rfl⟩

theorem cut_compact [TopologicalSpace C] [TopologicalSpace I] [T2Space C] [T2Space I]
    (T : ℕ) (φ : Domain C I → ℂ) : HasCompactSupport (arthur T φ) :=
  HasCompactSupport.of_support_subset_isCompact (cut_finite T φ).isCompact Set.Subset.rfl

def truncated (T : ℕ) (φ : Domain C I → ℂ) : L2 C I :=
  ⟨arthur T φ, memℓp_gen (summable_of_hasFiniteSupport (by
    apply (cut_finite T φ).subset
    exact fun x hx he => hx (by simp [he])))⟩

def projection (T : ℕ) : L2 C I →ₗ[ℂ] L2 C I where
  toFun f := truncated T f
  map_add' f g := by
    apply lp.ext; funext x
    change arthur T (⇑f + ⇑g) x = arthur T f x + arthur T g x
    simp only [cut, Pi.add_apply]; split <;> simp
  map_smul' a f := by
    apply lp.ext; funext x
    change arthur T (a • ⇑f) x = a • arthur T f x
    simp only [cut, Pi.smul_apply]; split <;> simp

theorem idempotent (T : ℕ) (f : L2 C I) :
    projection T (projection T f) = projection T f :=
  lp.ext (cut_twice T f)

theorem self_adjoint (T : ℕ) (f g : L2 C I) :
    ⟪projection T f, g⟫_ℂ = ⟪f, projection T g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change ⟪arthur T f i,g i⟫_ℂ = ⟪f i,arthur T g i⟫_ℂ
  simp only [cut]; split <;> simp

theorem orthogonal_residual (T : ℕ) (f g : L2 C I) :
    ⟪projection T f, g - projection T g⟫_ℂ = 0 := by
  rw [inner_sub_right, self_adjoint, self_adjoint T f (projection T g), idempotent, sub_self]

end LanglandsAutomorphic.TraceMaassSelberg

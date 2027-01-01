
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Truncation


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open scoped InnerProductSpace ComplexConjugate
open Sum

abbrev Wave (C : Type) := Domain C Unit → ℂ
variable {C : Type}
def core (φ : Wave C) (c : C) := φ (inl c)
def ray (φ : Wave C) (n : ℕ) := φ (inr ((),n))

/-- The base vertex can carry extra stabilizer mass. The bulk has mass
one in normalized coordinates. -/
def density (w : ℝ) : Domain C Unit → ℂ
  | inl _ => 1
  | inr (_,0) => Real.sqrt w
  | inr (_,_+1) => 1

variable [Fintype C]

def basePair (x y : C → ℂ) : ℂ := ∑ c, x c * conj (y c)

def pairing (w : ℝ) (T : ℕ) (φ ψ : Wave C) : ℂ :=
  basePair (core φ) (core ψ) + ((w : ℂ) * ray φ 0 * conj (ray ψ 0) +
    ∑ n ∈ Finset.range T, ray φ (n+1) * conj (ray ψ (n+1)))

def packet (w : ℝ) (T : ℕ) (φ : Wave C) : L2 C Unit :=
  truncated T (fun x => density w x * φ x)

theorem hilbert_pairing {w : ℝ} (hw : 0 < w) (T : ℕ) (φ ψ : Wave C) :
    ⟪packet w T ψ, packet w T φ⟫_ℂ = pairing w T φ ψ := by
  let f := fun x => ⟪packet w T ψ x, packet w T φ x⟫_ℂ
  have h : Summable f := lp.summable_inner _ _
  have hr := h.comp_injective Sum.inr_injective
  have h₀ : f (inr ((),0)) = (w : ℂ) * ray φ 0 * conj (ray ψ 0) := by
    have hs : (Real.sqrt w : ℂ) ^ 2 = w := by exact_mod_cast Real.sq_sqrt hw.le
    simp [f, packet, truncated, cut, height, density, ray, RCLike.inner_apply]
    rw [← hs]
    ring
  have h₁ (n : ℕ) : f (inr ((),n+1)) =
      if n < T then ray φ (n+1) * conj (ray ψ (n+1)) else 0 := by
    by_cases hn : n < T <;>
      simp [f, packet, truncated, cut, height, density, ray, RCLike.inner_apply,
        hn]
  rw [lp.inner_eq_tsum]
  change (∑' x, f x) = _
  rw [Summable.tsum_sum (h.comp_injective Sum.inl_injective) hr, tsum_fintype]
  change _ + (∑' x, (f ∘ inr) x) = _
  rw [hr.tsum_prod, tsum_fintype, Fintype.sum_unique (fun b : Unit => ∑' c, (f ∘ inr) (b,c))]
  have hN : Summable (fun n => f (inr ((),n))) := hr.prod_factor ()
  change _ + (∑' n, f (inr ((),n))) = _
  rw [hN.tsum_eq_zero_add, h₀, tsum_eq_sum (s := Finset.range T) (fun n hn => by
    rw [h₁, ite_eq_right (mt Finset.mem_range.mpr hn)])]
  unfold pairing basePair
  congr 1
  · apply Finset.sum_congr rfl
    intro c _
    simp [f, packet, truncated, cut, height, density, core, RCLike.inner_apply]
  · congr 1
    exact Finset.sum_congr rfl fun n hn => (h₁ n).trans (ite_eq_left (Finset.mem_range.mp hn))

theorem pairing_norm {w : ℝ} (hw : 0 < w) (T : ℕ) (φ : Wave C) :
    pairing w T φ φ = ((‖packet w T φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hilbert_pairing hw, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

theorem pairing_nonneg {w : ℝ} (hw : 0 < w) (T : ℕ) (φ : Wave C) :
    0 ≤ (pairing w T φ φ).re := by
  rw [pairing_norm hw, Complex.ofReal_re]
  exact sq_nonneg _

theorem pairing_succ (w : ℝ) (T : ℕ) (φ ψ : Wave C) :
    pairing w (T+1) φ ψ = pairing w T φ ψ + ray φ (T+1) * conj (ray ψ (T+1)) := by
  simp only [pairing, Finset.sum_range_succ, add_assoc]

theorem pairing_smul_left (w : ℝ) (T : ℕ) (a : ℂ) (φ ψ : Wave C) :
    pairing w T (a • φ) ψ = a * pairing w T φ ψ := by
  simp [pairing, basePair, core, ray, Finset.mul_sum, mul_add, mul_assoc,
    mul_left_comm]

theorem pairing_smul_right (w : ℝ) (T : ℕ) (a : ℂ) (φ ψ : Wave C) :
    pairing w T φ (a • ψ) = conj a * pairing w T φ ψ := by
  simp [pairing, basePair, core, ray, Finset.mul_sum, mul_add, mul_assoc,
    mul_left_comm]

end LanglandsAutomorphic.TraceMaassSelberg

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.GaloisMarks.FarImages
import GaussianModel.Foundations.Motives.GaloisMarks.Sections
import GaussianModel.Foundations.Motives.GaloisMarks.GridRounding

noncomputable section
namespace GaussianFoundations.Motives.Marks.Setup
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] (A : Setup D G)
  {w : ℕ} {e d h h' ℓ ξ ξ' ξ₀ P τ s x : ℝ} {X : L.Sub Unit}

structure Scale (w : ℕ) (e : ℝ) : Prop where
  data : A.BoundsData e⁻¹
  width : w = e⁻¹ ^ 7

def Steady (w : ℕ) (e τ s : ℝ) : Prop := ∀ ⦃ξ⦄, Beyond (w ^ 5) ξ → ∀ g x, |x| ≤ e ^ 3 → s - e ≤ rk (A.Y ξ g (τ + x)) ∧ rk (A.Y ξ g (τ + x)) ≤ s + e

structure Level [Fintype G] (w : ℕ) (e τ s : ℝ) (X : L.Sub Unit) : Prop extends A.Below w 0 (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X where
  steady : A.Steady w e τ s
  on : On (A.C.sites ∪ A.S) X
  probe {ξ : ℝ} : Beyond (w ^ 5) ξ → (s - 2 * e) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)
  strips {ξ h : ℝ} : Beyond (w ^ 5) ξ → h ∈ Icc e e⁻¹ → (s - 2 * e) * co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) ≤ 𝔼 g, exc X (A.Kb w (e ^ 5) h ξ g)

variable {A}

theorem BoundsData.scale {n : ℕ} (h : A.BoundsData n) : A.Scale (n ^ 7) (n : ℝ)⁻¹ := ⟨by simpa, by simp⟩

theorem BoundsData.ht_K [Fintype G] (k : A.BoundsData w) (f : Fits w ℓ h) (l : h ≤ w ^ 2 * ℓ) (p : 0 < h') (m : h' ≤ h) (ξ g) :
    Bdl (A.K w ξ ℓ h' g) ∧ ht (A.K w ξ ℓ h' g) ≤ w ^ 4 * exp (ξ - A.t) * (1 - rk (A.K w ξ ℓ h g)) := by
  have f' : Fits w ℓ h' := ⟨f.pos, f.le, p, m.trans f.thin⟩
  have := k.pos; have := f.pos; have := A.Γ_nonneg; have := f.thick
  refine ⟨A.bundle_strip_kernel _ _ f', ?_⟩
  grw [A.ht_K _ _ f', A.rk_K _ _ f, sub_sub_cancel, co, co, m]; gcongr
  grw [l, show A.Γ ≤ w by linarith [k.Γ_le]]; field_simp; linarith [k.gap 2 3, k.gap 0 3]

theorem BoundsData.light [Fintype G] [Locals L] (k : A.BoundsData w) (x : Trimmed (w ^ 9 * exp (-A.t)) X) (f : Fits w ℓ h) (l : h ≤ w ^ 2 * ℓ) (p : 0 ≤ ξ) (g) :
    Light (w ^ 11 * exp (ξ - A.t)) (A.K w ξ ℓ h g) X := by
  have := k.pos
  refine (Light.of_trimmed x (by positivity) (A.bundle_strip_kernel _ _ f) (k.ht_K f l f.thick le_rfl ξ g).2).mono ?_
  grw [show -A.t ≤ ξ - A.t by linarith, ← add_mul]; gcongr; linarith [k.gap 9 11, k.gap 4 11, (k.pow 11).pos]

theorem excess_K_sup_le [Fintype G] [Averages L] (f : Fits w ℓ h) (g') {Y} (o : On A.S Y) (g) (X) :
    exc X (A.K w ξ ℓ h g' ⊔ Y) ≤ exc X (A.K w ξ ℓ h g' ⊔ A.Y ξ' g τ) + exc (A.Y ξ' g τ) Y * co G w ℓ h := by
  have i {Y : L.Sub Unit} (o : On A.S Y) := (On.indep (A.on_K w ξ ℓ h g') o A.disjoint).rk_sup
  refine (excess_triangle₄ _ (A.K w ξ ℓ h g' ⊔ A.Y ξ' g τ) _).trans (add_le_add le_rfl ?_)
  rw [exc, exc, ← sup_sup_distrib_left, i o, i ((On _).sup (A.on_Y ..) o), A.rk_K _ _ f]; linarith

namespace Scale
variable (c : A.Scale w e)
include c

theorem pos : 0 < e := inv_pos.1 c.data.pos
theorem small : e ≤ 10000⁻¹ := le_inv_of_le_inv₀ (by norm_num) c.data.big
theorem le : A.BoundsData w := c.width ▸ c.data.pow 7
theorem inv : (w : ℝ)⁻¹ = e ^ 7 := by simp [c.width]

theorem gap (m n : ℕ) (k : m < n := by norm_num) : 0 < e ^ n ∧ 10000 * e ^ n ≤ e ^ m := ⟨pow_pos c.pos _, by simpa using c.data.inv_gap m n k⟩

theorem short (m : h ∈ Icc e e⁻¹) : Short w (e ^ 5) h :=
  ⟨pow_pos c.pos _, by linarith [c.gap 0 5], by linarith [c.inv, c.gap 5 7], c.pos.trans_le m.1,
    by linarith [c.width, c.data.gap 1 7, m.2, c.data.pos], by linarith [c.inv, c.gap 1 7, m.1]⟩

theorem flat (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) ≤ w ^ 2 * (e ^ 5 * (1 + e ^ 5)) := by
  have := c.pos; grw [m.2, c.width]; field_simp; linarith [c.gap 0 8]

theorem inv_pow_five_pow_five_le : (((w : ℝ) ^ 5) ^ 5)⁻¹ ≤ w ^ 2 * (((w : ℝ) ^ 5) ^ 2)⁻¹ := by have := c.le.pos; field_simp; exact (c.le.pow 17).one_le

theorem rk_mem (t : A.Steady w e τ s) (f : Beyond (w ^ 5) ξ) (g) : s - e ≤ rk (A.Y ξ g τ) ∧ rk (A.Y ξ g τ) ≤ s + e := by
  simpa only [add_zero] using t f g 0 (by simp [c.pos.le])

variable [Averages L] [Fintype G]

theorem expect_excess_le₂ (t : A.Steady w e τ s) (b : A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X) (l : ξ₀ < ξ) (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ')
    (n : |ξ - ξ'| ≤ e ^ 5) : 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g ⊔ A.Y ξ' g τ) ≤ 3 * e * cop G w := by
  have k := c.le; have i := k.fits (k.pow 5); have p : 0 < cop G w := i.co_pos; have := c.pos
  have key (g) : exc (A.Y ξ g (τ - (w : ℝ)⁻¹)) (A.Y ξ' g τ) ≤ 2 * e := by
    have : A.Y ξ g (τ - (w : ℝ)⁻¹) ≤ A.Y ξ' g (τ + -e ^ 3) := by
      refine (k.step_le (f.of_le k.pos.le (k.le_pow 5)) (f'.of_le k.pos.le (k.le_pow 5)) n (by linarith [c.inv, c.gap 5 7])
        (by linarith [c.gap 0 5]) g _).trans (Flag.step_le _ ?_)
      grw [show 12 * A.b / A.ι ≤ e⁻¹ from (div_le_iff₀ A.ι_pos).2 (by linarith [c.data.b, A.b_pos]), c.inv, show e⁻¹ * e ^ 5 = e ^ 4 by field_simp]
      linarith [c.gap 3 4, c.gap 3 7]
    grw [this, excess_of_ge₂ (Flag.step_le _ (by linarith [c.gap 0 3]))]
    linarith [t f' g (-e ^ 3) (by rw [abs_neg, abs_of_pos (by positivity)]), c.rk_mem t f' g]
  grw [Finset.expect_le_expect fun g _ => (excess_K_sup_le i g (A.on_Y ξ' g τ) g X).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (key g) p.le)),
    Finset.expect_add_distrib, b.le le_rfl f l, Fintype.expect_const, ← add_mul]
  gcongr; linarith [c.inv, c.gap 1 7]

variable [Stepanov L]

end Scale

variable (L) in
structure Leaves where
  τ : ℕ → ℝ
  X : ℕ → L.Sub Unit
  z : ℕ → L.Sub Unit
  r : ℕ → ℝ
  neutral (k) : Neutral (z k)
  mem (k) : r k ∈ Icc 0 1

variable (A) (B : Leaves L)

@[simp] def onStrips (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => A.Y ξ g (B.τ k)
  | (.upper, k) => B.X k
  | (.test, k) => B.z k
  | (.twist, k) => A.K w ξ (δ * (1 + δ)) (B.r k * h + h * δ) g

variable [Locals L]

@[simp] def atPlace (h ξ : ℝ) (g : G) (ω : PrimePlace L) : Kind × ℕ → (Loc ω.2 (D.thick h (ξ - A.t) ω)).Sub Unit
  | (.lower, k) => redAt _ _ (A.Y ξ g (B.τ k))
  | (.upper, k) => redAt _ _ (A.Y (ξ + log ω.1) (g * A.F ω) (B.τ k))
  | (.test, k) => redAt _ _ (B.z k)
  | (.twist, k) => twistAt _ _ (D.thick (B.r k * h) (ξ - A.t) ω)

variable [Fintype G]

variable {A} [Averages L] [Stepanov L]

end GaussianFoundations.Motives.Marks.Setup

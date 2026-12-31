
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Group.AddChar
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

/-- Integer presentation. The value at zero is immaterial. -/
structure Datum (F : Type*) [Field F] [TopologicalSpace F] [MeasurableSpace F] where
  v : F → ℤ
  mul_v : ∀ {x y}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  p : F
  hp : p ≠ 0
  vp : v p = 1
  B : ℤ → AddSubgroup F
  mem : ∀ {x n}, x ∈ B n ↔ x = 0 ∨ n ≤ v x
  compact : ∀ n, IsCompact (B n : Set F)
  opened : ∀ n, IsOpen (B n : Set F)
  basis : ∀ {s : Set F}, s ∈ 𝓝 0 → ∃ n, (B n : Set F) ⊆ s
  q : ℕ
  hq : 1 < q
  μ : Measure F
  haar : μ.IsAddHaarMeasure
  vol : ∀ n, (μ.real (B n : Set F) : ℂ) = (q : ℂ) ^ (-n)
  ψ : AddChar F ℂ
  trivial : ∀ x ∈ B 0, ψ x = 1
  conductor : ∃ x ∈ B (-1), ψ x ≠ 1

namespace Datum
variable (D : Datum F) {i j : ℤ} {x y : F}

def Q : ℂ := D.q

theorem Q_ne : D.Q ≠ 0 := by
  unfold Q
  exact_mod_cast (show D.q ≠ 0 by have := D.hq; omega)

theorem Q_one : D.Q ≠ 1 := by
  unfold Q
  exact_mod_cast D.hq.ne'

theorem mono (h : i ≤ j) : D.B j ≤ D.B i :=
  fun _ hx => D.mem.mpr ((D.mem.mp hx).imp_right (h.trans ·))

theorem mul_B (hx : x ∈ D.B i) (hy : y ∈ D.B j) : x * y ∈ D.B (i + j) := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  apply D.mem.mpr
  right
  rw [D.mul_v a b]
  exact add_le_add ((D.mem.mp hx).resolve_left a) ((D.mem.mp hy).resolve_left b)

theorem v_one : D.v 1 = 0 := by
  have h := D.mul_v one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem v_inv (hx : x ≠ 0) : D.v x⁻¹ = -D.v x := by
  have h := D.mul_v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, D.v_one] at h
  omega

theorem v_pow (k : ℕ) : D.v (D.p ^ k) = k := by
  induction k with
  | zero => simp [D.v_one]
  | succ k ih => rw [pow_succ, D.mul_v (pow_ne_zero k D.hp) D.hp, ih, D.vp]; simp

theorem v_p (k : ℤ) : D.v (D.p ^ k) = k := by
  cases k with
  | ofNat k => simpa using D.v_pow k
  | negSucc k =>
    rw [zpow_negSucc, D.v_inv (pow_ne_zero _ D.hp), D.v_pow]
    omega

theorem power (k : ℤ) : D.p ^ k ∈ D.B k := D.mem.mpr (.inr (D.v_p k).ge)

theorem shift (k n : ℤ) (x : F) : D.p ^ k * x ∈ D.B n ↔ x ∈ D.B (n - k) := by
  by_cases h : x = 0
  · simp [h]
  rw [D.mem, D.mem, D.mul_v (zpow_ne_zero _ D.hp) h, D.v_p,
    or_iff_right (mul_ne_zero (zpow_ne_zero _ D.hp) h), or_iff_right h]
  omega

def shell (k : ℤ) : Set F := (D.B k : Set F) \ (D.B (k + 1) : Set F)

def U : Set F := D.shell 0

theorem shell_iff : x ∈ D.shell i ↔ x ≠ 0 ∧ D.v x = i := by
  change x ∈ D.B i ∧ x ∉ D.B (i + 1) ↔ _
  rw [D.mem, D.mem]
  by_cases h : x = 0 <;> simp [h]; omega

theorem unit_iff : x ∈ D.U ↔ x ≠ 0 ∧ D.v x = 0 := D.shell_iff

theorem one_unit : 1 ∈ D.U := D.unit_iff.mpr ⟨one_ne_zero, D.v_one⟩

theorem mul_unit (hx : x ∈ D.U) (hy : y ∈ D.U) : x * y ∈ D.U := by
  obtain ⟨a,b⟩ := D.unit_iff.mp hx
  obtain ⟨c,d⟩ := D.unit_iff.mp hy
  exact D.unit_iff.mpr ⟨mul_ne_zero a c, by rw [D.mul_v a c, b, d, add_zero]⟩

theorem inv_unit (hx : x ∈ D.U) : x⁻¹ ∈ D.U := by
  obtain ⟨a,b⟩ := D.unit_iff.mp hx
  exact D.unit_iff.mpr ⟨inv_ne_zero a, by rw [D.v_inv a, b, neg_zero]⟩

theorem shift_shell (k n : ℤ) (x : F) :
    D.p ^ k * x ∈ D.shell n ↔ x ∈ D.shell (n - k) := by
  change D.p ^ k * x ∈ D.B n ∧ D.p ^ k * x ∉ D.B (n+1) ↔ x ∈ D.B (n-k) ∧ x ∉ D.B (n-k+1)
  rw [D.shift, D.shift, show n+1-k = n-k+1 by omega]

theorem scale_unit (i : ℤ) (x : F) : D.p ^ (-i) * x ∈ D.U ↔ x ∈ D.shell i := by
  rw [U, D.shift_shell, zero_sub, neg_neg]

theorem shell_add (hx : x ∈ D.shell i) (hy : y ∈ D.B (i+1)) : x + y ∈ D.shell i :=
  ⟨(D.B i).add_mem hx.1 (D.mono (by omega : i ≤ i+1) hy),
    fun h => hx.2 (((D.B (i+1)).add_mem_cancel_right hy).mp h)⟩

theorem unit_compact : IsCompact D.U := (D.compact 0).diff (D.opened _)

theorem annihilator (n : ℤ) (y : F) :
    (∀ t ∈ D.B n, D.ψ (t * y) = 1) ↔ y ∈ D.B (-n) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z,hz,hnz⟩ := D.conductor
    have hy : y ≠ 0 := fun e => hn (e ▸ (D.B _).zero_mem)
    have hv := not_le.mp (fun he => hn (D.mem.mpr (.inr he)))
    have hi : y⁻¹ ∈ D.B (n+1) := D.mem.mpr (.inr (by rw [D.v_inv hy]; omega))
    have hm := D.mul_B hz hi
    rw [show -1 + (n+1) = n by omega] at hm
    exact hnz (by simpa [mul_assoc, hy] using h _ hm)
  · intro h t ht
    exact D.trivial _ (by simpa using D.mul_B ht h)

end Datum

end LFInfra.TateFourier

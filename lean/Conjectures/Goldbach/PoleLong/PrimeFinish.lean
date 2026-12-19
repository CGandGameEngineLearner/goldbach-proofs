import Conjectures.Goldbach.PoleLong.PrimeBudget
import Conjectures.Goldbach.PoleLong.ScanEndpoint

/-! The signed variant is unconditional. The original boxed problem follows
from a saving for a single logarithmic energy on each prime interval. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Radial Partial Finset Polynomial Filter

theorem energy_frame : ∀ᶠ Y : ℕ in atTop, target Y →
    ∀ a : Fin 30, a.val.Coprime 30 → ∀ z : ℝ, |z| ≤ 1 →
    ∀ g : ℝ[X], g.natDegree ≤ deg Y →
      (cap Y:ℝ) * (eval z g)^2 ≤ ∑ i ∈ samples Y a, (eval (value i) g)^2 := by
  filter_upwards [sample_lower,cost_budget] with Y hs hb
  intro ht a ha z hz g hg
  obtain ⟨hl,hb⟩ := hb
  have hc := (hs a ha).2
  have he := class_energy ha hl ht hc
  obtain ⟨hd,hm⟩ := numeric_test hl hb hc
  have hr := robust_of_energy (sample_proper ha)
    (show 0 < allowance Y by
      unfold allowance
      have : 0 < Real.log Y := by linarith
      positivity) hd he
  have hf := frame (sample_inj ha) (sample_proper ha).1 (Real.exp_pos _).le hr hz hg
  apply le_of_mul_le_mul_left _ (show 0 < ((deg Y:ℝ)+1)^2 *
    Real.exp (16*deg Y*allowance Y) by positivity)
  exact le_trans (by rw [← mul_assoc,mul_comm _ (cap Y:ℝ)]
                     exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)) hf

theorem energy_block : ∀ᶠ Y : ℕ in atTop, target Y →
    ∀ n : ℕ, 93 ≤ n → n ≤ Y → 2*Y ≤ 3*n → Scan.taskAt n := by
  filter_upwards [energy_frame] with Y h
  intro ht n hn hy hx
  apply goal_of_edgeTest hn
  intro p hp _
  left
  by_contra hd
  obtain ⟨g,hg,q,hq,hb⟩ := peak hn hp hd
  have hdeg := Scan.degree_mono (by omega : 1 ≤ n) hy
  have hcap : cap n ≤ cap Y := by unfold cap; omega
  have ha : (tag p).val.Coprime 30 := reduced hn hp
  have hs : samples Y (tag p) ⊆ fibre n p :=
    (in_core ha hx).trans (core_subset le_rfl hy (tag p))
  have h₁ {i : ℕ} (hi : i ∈ central n) :
      (cap n:ℝ) * (eval (value i) g)^2 ≤ ∑ j ∈ fibre n p, (eval (value j) g)^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) (sq_nonneg _)).trans
      ((h ht _ ha _ (prime_value_bound (mem_filter.mp hi).2) g (hg.trans hdeg)).trans
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _))
  have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cap n))
    (sq_nonneg (|eval (value p) g| - |eval (value q) g|))
  rw [sub_sq,sq_abs,sq_abs] at hv
  linarith [h₁ hp,h₁ (mem_filter.mp hq).1]

theorem failure_energy : ∀ᶠ Y : ℕ in atTop,
    ∀ n : ℕ, 93 ≤ n → n ≤ Y → 2*Y ≤ 3*n → ¬Scan.taskAt n →
      (Y:ℝ)^2 < 8388608 * ((deg Y:ℝ)+1) * Real.log Y * energy (pool Y) := by
  filter_upwards [energy_block] with Y hb
  exact fun n hn hy hx hf => lt_of_not_ge fun ht => hf (hb ht n hn hy hx)

/-- One pair of prime intervals at each dyadic scale, independent of n. -/
def sparseInput : Prop := ∀ᶠ k : ℕ in atTop, target (3*2^k) ∧ target (4*2^k)

theorem from_energy (h : sparseInput) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := eventually_atTop.mp energy_block
  refine ⟨max (max 93 B) (2*2^K),fun n hn _ => ?_⟩
  let k := Nat.log 2 (n/2)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₁ : 2^k ≤ n/2 := Nat.pow_log_le_self _ (by omega)
  have h₂ : n/2 < 2^k*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  rcases le_total n (3*2^k) with h'|h'
  · exact hB (3*2^k) (by omega) (hK k hk).1 n (by omega) h' (by omega)
  · exact hB (4*2^k) (by omega) (hK k hk).2 n (by omega) (by omega) (by omega)

theorem frozen_of_energy (h : sparseInput) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact from_energy h

/-- Exact task with only the interval constraint on h removed. -/
theorem frozen_signed : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp signed_eventually
  refine ⟨N,fun n hn _ => ?_⟩
  obtain ⟨h,hs,hr,hm⟩ := hN n hn
  exact ⟨h,fun p hp => Classical.byContradiction fun hne => hp (hs p hne).1,hr,
    fun a => (hm a).1⟩

end HeckeShadow.Jacobi

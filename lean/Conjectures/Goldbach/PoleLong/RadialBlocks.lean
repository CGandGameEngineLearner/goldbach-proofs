import Conjectures.Goldbach.PoleLong.RadialSampling
import Conjectures.Goldbach.PoleLong.RadialPeak
import Conjectures.Goldbach.PoleLong.ScanBlock

/-! Samples in the common part of a block control every polynomial
needed by every central interval in that block. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Partial Polynomial Filter
open scoped Classical

def filled (Y : ℕ) (F : Finset ℕ) : Prop :=
  ∀ j ∈ range (deg Y+1), 8*cap Y ≤ (window angle F (deg Y+1) j).card

def core (X Y : ℕ) (a : Fin 30) :=
  cls ((Icc ((Y+2)/3) ((2*X)/3)).filter Nat.Prime) a

def full (X Y : ℕ) : Prop :=
  ∀ a : Fin 30, a.val.Coprime 30 → filled Y (core X Y a)

theorem core_subset {X Y n : ℕ} (hx : X ≤ n) (hy : n ≤ Y) (a : Fin 30) :
    core X Y a ⊆ cls (central n) a := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hpr⟩,ha⟩

theorem sampling_at_prime {Y p : ℕ} {F : Finset ℕ}
    (hf : ∀ i ∈ F, Nat.Prime i) (h : filled Y F) (hp : Nat.Prime p)
    {g : ℝ[X]} (hg : g.natDegree ≤ deg Y) :
    (cap Y:ℝ) * (eval (value p) g)^2 ≤ ∑ i ∈ F, (eval (value i) g)^2 := by
  obtain ⟨c,hc⟩ := represent (Nat.lt_succ_of_le hg)
  have he {i : ℕ} (hi : Nat.Prime i) :
      eval (value i) g = series (deg Y+1) c (angle i) := by
    obtain ⟨hl,hr⟩ := abs_le.mp (prime_value_bound hi)
    rw [← hc,angle,Real.cos_arccos hl hr]
  rw [he hp]
  refine (sampling (Nat.succ_pos _) h c (angle p)).trans_eq ?_
  exact sum_congr rfl fun i hi => by rw [he (hf i hi)]

theorem drop_from_core {n Y p : ℕ} {F : Finset ℕ} (hn : 93 ≤ n) (hy : n ≤ Y)
    (hp : p ∈ central n) (hs : F ⊆ fibre n p) (h : filled Y F) : canDrop n p := by
  by_contra hd
  obtain ⟨g,hg,q,hq,hb⟩ := peak hn hp hd
  have hdeg := Scan.degree_mono (by omega : 1 ≤ n) hy
  have hcap : cap n ≤ cap Y := by unfold cap; omega
  have prime : ∀ i ∈ F, Nat.Prime i := fun _ hi =>
    (mem_filter.mp (mem_filter.mp (hs hi)).1).2
  have h₁ {i : ℕ} (hi : i ∈ central n) :
      (cap n:ℝ) * (eval (value i) g)^2 ≤ ∑ j ∈ fibre n p, (eval (value j) g)^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) (sq_nonneg _)).trans
      ((sampling_at_prime prime h (mem_filter.mp hi).2 (hg.trans hdeg)).trans
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _))
  have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cap n))
    (sq_nonneg (|eval (value p) g| - |eval (value q) g|))
  rw [sub_sq,sq_abs,sq_abs] at hv
  linarith [h₁ hp,h₁ (mem_filter.mp hq).1]

theorem full.block {X Y : ℕ} (h : full X Y) (hx : 93 ≤ X) :
    ∀ n ∈ Icc X Y, GoalAt n := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hm := hx.trans hl
  apply goal_of_edgeTest hm
  intro p hp _
  exact Or.inl (drop_from_core hm hu hp (core_subset hl hu (tag p))
    (h (tag p) (reduced hm hp)))

def gridTest (k : ℕ) : Prop :=
  let b := 2^k
  full (2*b) (3*b) ∧ full (3*b) (4*b)

theorem grid_block {k : ℕ} (hk : 93 ≤ 2*2^k) (h : gridTest k) :
    ∀ n ∈ Icc (2*2^k) (4*2^k), GoalAt n := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rcases le_total n (3*2^k) with h'|h'
  · exact h.1.block hk n (mem_Icc.mpr ⟨hl,h'⟩)
  · exact h.2.block (by omega) n (mem_Icc.mpr ⟨h',hu⟩)

theorem from_grid (h : ∀ᶠ k : ℕ in atTop, gridTest k) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨max 186 (2*2^K),fun n hn _ => ?_⟩
  let k := Nat.log 2 (n/2)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₁ : 2^k ≤ n/2 := Nat.pow_log_le_self _ (by omega)
  have h₂ : n/2 < 2^k*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact grid_block (k:=k) (by omega) (hK k hk) n (mem_Icc.mpr ⟨by omega,by omega⟩)

end HeckeShadow.Radial

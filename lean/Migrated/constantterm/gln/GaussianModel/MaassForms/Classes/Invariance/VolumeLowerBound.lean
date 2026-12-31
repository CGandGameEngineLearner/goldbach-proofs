-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Classes.Invariance.VolumeInvariance

noncomputable section
namespace Maass.Invariance
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Products Finset
open scoped Nat

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] {𝓕 : Varieties Ω ι} {𝓖 : Varieties Ω' ι'} {𝓥 : Products Ω ι} {𝓦 : Products Ω' ι'} {t : κ ↪ ι} {e : κ ↪ ι'}
  {s : κ → ℝ} {X R : ∀ n, Sys (Ω n)} {S : Set ι}

theorem exists_isSub_of_incl (h : 𝓕.Incl X R) (x : 𝓕.Over X) (r : 𝓕.Over R) : ∃ K C : ∀ n, Sys (Ω n),
    (∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (R n) ∧ (C n).Over (𝓕.const n) (𝓕.const n)) ∧ Tendsto (fun n => (K n).rank / (R n).rank) 𝓕.𝒰 (𝓝 1) ∧
      𝓕.Over K ∧ 𝓕.Incl X K ∧ 𝓕.Incl K (X * C) := by
  obtain ⟨δ, z, h⟩ : ∃ δ : I → ℝ, Tendsto δ 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) (δ n) (X n) (R n) :=
    let ⟨k, z, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun j : ℕ => h (1 / (j + 1)) (by positivity)))).exists
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat.comp z, h⟩
  have : ∀ᶠ n in 𝓕.𝒰, ∃ K C : Sys (Ω n), (K.IsSub (𝓕.const n) (R n) ∧ C.Over (𝓕.const n) (𝓕.const n)) ∧ 1 - δ n ≤ K.rank / (R n).rank ∧
      K.Over (𝓕.const n) (𝓕.field n) ∧ Sys.Incl (𝓕.const n) (2 * δ n) (X n) K ∧ Sys.Incl (𝓕.const n) (2 * δ n) K (X n * C) := by
    filter_upwards [h, x, r, z.eventually_le_const (u := 4⁻¹) (by simp)] with n ⟨Q, N, A, M, B, q, z, e, e', l, d, s⟩ x o le
    have sub := e' ▸ Sys.isSub_sys (Sys.over_sys.1 (e ▸ x.mul (Sys.over_const q z))).1 l B
    have p := o.pos
    rw [sup_comm, Hulls.exc_sup_eq_sub_of_le l, ← Sys.rank_sys, e'] at s
    have d0 : 0 ≤ δ n := nonneg_of_mul_nonneg_left (dist_nonneg.trans d) p
    have b : 3 / 4 * (R n).rank ≤ exc N B := by nlinarith
    have a : (R n).rank / 2 ≤ exc N A := by nlinarith [Hulls.excess_le_add_inf₂ N B A, Hulls.dist_inf_eq N A B, exc_nonneg (N ⊓ B) A]
    refine ⟨_, _, ⟨sub, Sys.over_const q z⟩, (le_div_iff₀ p).2 (by simp; linarith), sub.over o (by simp; linarith),
      Sys.incl_sys_iff.2 ⟨Q, N, A, q, z, e, le_rfl, by nlinarith, by rw [excess_eq_zero₂.2 le_sup_left]; nlinarith⟩,
      e ▸ Sys.incl_sys le_rfl (by rw [dist_comm]; nlinarith) (by nlinarith)⟩
  obtain ⟨K, this⟩ := skolem.1 this; obtain ⟨C, h⟩ := skolem.1 this
  refine ⟨K, C, h.mono fun _ h => h.1, Tendsto.squeeze' (by simpa using z.const_sub 1) tendsto_const_nhds (h.mono fun _ h => h.2.1)
    (h.mono fun _ h => div_le_one_of_le₀ h.1.1.rank_le (Sys.rank_nonneg _)), h.mono fun _ h => h.2.2.1, fun ε p => ?_, fun ε p => ?_⟩ <;>
    filter_upwards [h, z.eventually_le_const (half_pos p)] with n h l
  exacts [h.2.2.2.1.mono (by linarith), h.2.2.2.2.mono (by linarith)]

variable (𝓕) in
theorem eventually_up_others (S) : ∀ᶠ k in 𝓕.slow, 𝓕.upChow k (𝓕.otherRulings S) = (𝓕.scale k).otherRulings S :=
  (eventually_all.2 𝓕.up_ruling).mono fun _ h => by simp [otherRulings, h]

variable [Nonempty κ] [Nonempty ι] [Nonempty ι']

section
variable (f : (𝓥.overOthers t).Hom 𝓦 e s) (onto : Function.Surjective e)
include onto

end

def pairs (𝓕 : Varieties Ω ι) (g : (∀ n, Sys (Ω n)) → 𝓖.Cl) : Set (𝓕.Chow × 𝓖.Chow) := (fun X => ((𝓕.cls X : 𝓕.Chow), (g X : 𝓖.Chow))) '' {X | 𝓕.Rational X}

omit [Nonempty ι] [Nonempty ι'] in
theorem mem_pairs (g : (∀ n, Sys (Ω n)) → 𝓖.Cl) (x : 𝓕.Rational X) : ((𝓕.cls X : 𝓕.Chow), (g X : 𝓖.Chow)) ∈ Algebra.adjoin ℝ (pairs 𝓕 g) :=
  Algebra.subset_adjoin ⟨X, x, rfl⟩

end Maass.Invariance

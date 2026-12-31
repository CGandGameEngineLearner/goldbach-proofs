-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Variety.Axiomatic.Limits.HullMonotonicity

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι} [DecidableEq ι]
  {N : ∀ n, Sys (Ω n)} {a : ι → ℝ} {s : Finset ι} {ε Λ : ℝ}

open Stable

namespace Boxes
variable (F G : Boxes 𝓕)

def stable (s : Finset ι) (N : ∀ n, Sys (Ω n)) (Λ : ℝ) : ℝ := ⨅ P : Pad F, 𝓕.hullIn (P.sys * N) (P.unit s) Λ

instance : Nonempty (Pad F) := nonempty_of_neBot (F.late ∅)

theorem stable_le (P : Pad F) (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) : F.stable s N Λ ≤ 𝓕.hullIn (P.sys * N) (P.unit s) Λ :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun P => hullIn_nonneg (P.over.mul x) (P.unit_pos s) l⟩ P

theorem eventually_hullIn_lt (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) {b} (lt : F.stable s N Λ < b) : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
    ∀ Z, 𝓕.Rational Z → (∀ i ∈ s, 𝓕.deg Z i ≤ δ i) → ∀ᶠ Q in F.late s, 𝓕.hullIn (Q.sys * (Z * N)) (Q.unit s) Λ < b := by
  obtain ⟨P, lt⟩ := exists_lt_of_ciInf_lt lt
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) Λ
  obtain ⟨δ, d, h⟩ := lemma_16_1 P s e
  exact ⟨_, fun i => mul_pos d (P.pos i), fun Z z le => (h Z z le).mono fun Q h => by rw [← mul_assoc]; linarith [h.hullIn_le x l]⟩

theorem tendsto_stable (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) : Tendsto (fun P : Pad F => 𝓕.hullIn (P.sys * N) (P.unit s) Λ) (F.late s) (𝓝 (F.stable s N Λ)) :=
  tendsto_order.2 ⟨fun _ lt => .of_forall fun P => lt.trans_le (F.stable_le P s x l), fun _ lt =>
    let ⟨_, d, h⟩ := F.eventually_hullIn_lt s x l lt; by simpa using h 1 .one fun i _ => by simp [(d i).le]⟩

theorem exists_rational_eventually_of_absorbs {F : Boxes 𝓕} {p : Pad F → Prop} (h : ∀ᶠ P in F.late .univ, p P) :
    ∃ X, 𝓕.Rational X ∧ ∀ᶠ η in 𝓝 (0 : ℝ), ∀ (e : 0 < η) (O : Base F), O.Absorbs X → p ⟨O, fun _ => η, fun _ => e⟩ :=
  let ⟨X, x, h⟩ := eventually_iff_forall_pad_absorbs.1 h
  ⟨X, x, (Tendsto.eventually (f := fun (η : ℝ) _ => η) (tendsto_pi.2 fun _ => by simp only [Finset.mem_univ, ite_true]; exact tendsto_id) h).mono
    fun η h e O => h ⟨O, fun _ => η, fun _ => e⟩ rfl⟩

theorem stable_eq (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) : F.stable s N Λ = 𝓕.hullOver s N Λ := by
  refine le_antisymm (ge_of_tendsto' (tendsto_hullOver s x l) fun T => Degree.le_of_small (fun ε => 𝓕.hullIn (T.sys * N) (T.unit s) Λ + ε * Λ) fun ε e => ?_)
    (le_ciInf fun P => (P.base.isPad P.pos).hullOver_le s x l)
  obtain ⟨δ, d, h⟩ := exists_corankDominated 𝓕 e
  have widths (i) : ∀ᶠ Q in F.late s, (i ∈ s → Q.width i ≤ δ * T.width i) ∧ (i ∉ s → T.width i ≤ δ * Q.width i) := by
    have t := Limits.tendsto_width (F := F) s i
    split at t
    · rename_i hi; exact (t.eventually_le_const (mul_pos d (T.width_pos i))).mono fun _ h => ⟨fun _ => h, fun n => (n hi).elim⟩
    · rename_i hi; exact ((t.const_mul_atTop d).eventually_ge_atTop (T.width i)).mono fun _ h => ⟨fun m => (hi m).elim, fun _ => h⟩
  obtain ⟨Q, ab, w⟩ := ((eventually_base_absorbs s T.rational).and (eventually_all.2 widths)).exists
  have := h s T.isPad (Q.base.isPad Q.pos) .one (by simpa using ab.takes.absorbed_pad fun i => (Q.pos i).le)
    (fun i m => ⟨(w i).1 m, by simpa using (mul_pos d (T.width_pos i)).le⟩) fun i m => ⟨(w i).2 m, by simpa using (mul_pos d (Q.pos i)).le⟩
  rw [mul_one] at this
  exact (F.stable_le Q s x l).trans (this.hullIn_le x l)

end Boxes

end
end Maass.Varieties.Printed.Limits

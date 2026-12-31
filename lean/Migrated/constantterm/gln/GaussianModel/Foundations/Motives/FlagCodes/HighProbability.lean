-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Integers.PrimeIntervals
import GaussianModel.Foundations.Motives.GaloisMarks.Defs

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window most primesIn window_apply weight_pos most_iff)
variable {I J α : Type*} [MeasurableSpace α] {l l' : Filter I} {μ : I → Measure α} {Q : I × α → Prop}

def probably (l : Filter I) (μ : I → Measure α) : Filter (I × α) :=
  .comk (fun S => Tendsto (fun i => μ i {v | (i, v) ∈ S}) l (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun _ h _ s => tendsto_nhds_bot_mono' h fun _ => measure_mono fun _ m => s m)
    fun _ h _ k => tendsto_nhds_bot_mono' ((h.add k).trans_eq (by simp)) fun i => measure_union_le (μ := μ i) (Prod.mk i ⁻¹' _) (Prod.mk i ⁻¹' _)

theorem probably_iff : (∀ᶠ x in probably l μ, Q x) ↔ ∀ c > 0, ∀ᶠ i in l, μ i {v | ¬Q (i, v)} ≤ .ofReal c := by
  refine ENNReal.tendsto_nhds_zero.trans ⟨fun h c p => h _ (by simpa), fun h c p => ?_⟩
  obtain ⟨d, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  exact (h d (by simpa using p)).mono fun _ h => h.trans l.le

theorem probably_of_ae (h : ∀ᶠ i in l, ∀ᵐ v ∂μ i, Q (i, v)) : ∀ᶠ x in probably l μ, Q x :=
  probably_iff.2 fun _ _ => h.mono fun _ h => (ae_iff.1 h).trans_le zero_le

theorem probably_of {P : I → Prop} (h : ∀ᶠ i in l, P i) : ∀ᶠ x in probably l μ, P x.1 := probably_of_ae (h.mono fun _ h => .of_forall fun _ => h)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {ε c : ℝ}

theorem markov {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} {P : α → Prop} (i : Integrable f ν) (e : 0 < ε) (l : ∫ v, f v ∂ν ≤ ε * c)
    (h : ∀ᵐ v ∂ν, 0 ≤ f v ∧ (f v < ε → P v)) : ν {v | ¬P v} ≤ .ofReal c := by
  refine (measure_mono_ae (t := {v | ε ≤ f v}) (h.mono fun v h n => not_lt.1 (mt h.2 n))).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (h.mono fun _ => And.left) i ε).trans l) e)

theorem _root_.GaussianFoundations.Motives.WithError.fails {Q : L.Place → ℝ → Prop} {P : L.Place → Prop} (h : WithError D p (ε * c) Q) (e : 0 < ε)
    (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → 0 ≤ η ∧ (η < ε → P v)) : placesOver D p {v | ¬P v} ≤ .ofReal c :=
  let ⟨_, i, l, h⟩ := h; markov i e l ((h.and k).mono fun _ h => h.2 _ h.1)

variable (D) in
def mostPrimes : Filter Nat.Primes := (most D).map Prod.fst

end GaussianFoundations.Motives.Arms

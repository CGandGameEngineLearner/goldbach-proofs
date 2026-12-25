import Mathlib
import Conjectures.Bsd.ClosureTransHwSweetSpotV1

namespace Conjectures.Bsd.TransHwSsHwFlatsEucSampleAux

open Conjectures.Bsd.TransHwSweetSpotV1.EucGain
open Finset
open scoped BigOperators

section
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma around (f : G → ℝ) (a : G) : (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma pairs (f : G → G → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 a, 𝔼 x, f x (x + a) := by
  symm
  rw [expect_comm]
  exact expect_congr rfl (fun x _ =>
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl))

lemma subadd {d : G → G → ℝ} (h : Square d) (bit : ∀ a : G, a + a = 0)
    (a b : G) : shift d (a + b) ≤ shift d a + shift d b := by
  have s (x : G) :
      d x (x + (a + b)) + d (x + a) (x + a + (a + b)) ≤
      d x (x + a) + d (x + a) (x + a + b) + d (x + b) (x + b + a) + d x (x + b) := by
    rw [add_assoc x a (a + b), ← add_assoc a, bit, zero_add, add_assoc x,
      (add_assoc x b a), add_comm b a, h.comm (x + a) (x + (a + b)),
      h.comm (x + b) (x + (a + b))]
    exact h.quad ..
  have sum := expect_le_expect (s := univ) (fun x _ => s x)
  simp only [expect_add_distrib,
    around (fun x => d x (x + (a + b))) a, around (fun x => d x (x + a)) b,
    around (fun x => d x (x + b)) a] at sum
  unfold shift
  linarith

lemma grid {d : G → G → ℝ} (h : Square d) (bit : ∀ a : G, a + a = 0)
    {ι : Type} (f : ι → G) (s : Finset ι) :
    shift d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, shift d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shift, h.self]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (subadd h bit ..).trans (add_le_add le_rfl ih)

lemma find_near {ι S : Type} [Fintype ι] [Fintype S] [Nonempty S]
    (f : ι → S → ℝ) {e : ℝ} (h : ∀ i, scatter (f i) ≤ e) :
    ∃ x, ∀ i, |f i x - (𝔼 y, f i y)| ≤ Fintype.card ι * e := by
  have b : (𝔼 x, ∑ i, |f i x - (𝔼 y, f i y)|) ≤ Fintype.card ι * e := by
    rw [expect_sum_comm]
    apply (sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans
    simp
  obtain ⟨x, _, t⟩ := exists_le_of_expect_le univ_nonempty b
  exact ⟨x, fun i => (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ i)).trans t⟩

lemma scatter_shift (f : G → ℝ) (a : G) :
    scatter (fun x => f (x + a)) = scatter f := by
  unfold scatter
  rw [around]
  exact around (fun x => |f x - _|) _

def pullQ {S T : Type} (p : QuadMetric S) (g : T → S) : QuadMetric T where
  d x y := p.d (g x) (g y)
  nonneg x y := p.nonneg _ _
  sq := ⟨fun x => p.sq.self _, fun x y => p.sq.comm _ _, fun a b c e => p.sq.quad _ _ _ _⟩

lemma sample_cube {k : ℕ} (p : QuadMetric G) (bit : ∀ x : G, x + x = 0)
    {e : ℝ} (h : Concentrated p e) (a : Fin k → G) :
    ∃ q : QuadMetric (Finset (Fin k)), ∀ s t : Finset (Fin k),
      |q.d s t ^ 2 - shift (fun x y => p.d x y ^ 2) (∑ i ∈ symmDiff s t, a i)| ≤
        (Fintype.card (Finset (Fin k) × Finset (Fin k)) : ℝ) * e := by
  let f (st : Finset (Fin k) × Finset (Fin k)) (x : G) :=
    let y := x + ∑ i ∈ st.1, a i
    p.d y (y + ∑ i ∈ symmDiff st.1 st.2, a i) ^ 2
  have cost st : scatter (f st) ≤ e :=
    le_trans (scatter_shift (fun x => p.d x (x + _) ^ 2) _).le (h _)
  obtain ⟨x, l⟩ := find_near f cost
  refine ⟨pullQ p (fun s => x + ∑ i ∈ s, a i), fun s t => ?_⟩
  have avg : (𝔼 y, f (s, t) y) = shift (fun x y => p.d x y ^ 2) (∑ i ∈ symmDiff s t, a i) :=
    around (fun y => p.d y (y + _) ^ 2) _
  have id : x + (∑ i ∈ t, a i) = x + (∑ i ∈ s, a i) + ∑ i ∈ symmDiff s t, a i := by
    rw [add_assoc, add_right_inj]
    have as_filter (s : Finset (Fin k)) :
        (∑ i ∈ s, a i) = ∑ i, if i ∈ s then a i else 0 := by
      rw [← sum_filter]
      simp
    rw [as_filter t, as_filter s, as_filter (symmDiff s t), ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases u : i ∈ s <;> by_cases v : i ∈ t <;> simp [u, v, bit, mem_symmDiff]
  rw [← avg]
  change |p.d (x + ∑ i ∈ s, a i) (x + ∑ i ∈ t, a i) ^ 2 - _| ≤ _
  rw [id]
  exact l (s, t)

lemma near_max {k : ℕ} (p : QuadMetric G) (bit : ∀ x : G, x + x = 0)
    (a : Fin k → G) {w δ : ℝ} (d0 : 0 ≤ δ)
    (edge : ∀ i, shift (fun x y => p.d x y ^ 2) (a i) ≤ w)
    (diag : k * w - δ ≤ shift (fun x y => p.d x y ^ 2) (∑ i, a i)) (s : Finset (Fin k)) :
    |shift (fun x y => p.d x y ^ 2) (∑ i ∈ s, a i) - s.card * w| ≤ δ := by
  have high (t : Finset (Fin k)) :
      shift (fun x y => p.d x y ^ 2) (∑ i ∈ t, a i) ≤ t.card * w := by
    apply (grid p.sq bit a t).trans
    simpa using sum_le_card_nsmul t _ _ (fun i _ => edge i)
  have h := subadd p.sq bit (∑ i ∈ s, a i) (∑ i ∈ sᶜ, a i)
  rw [sum_add_sum_compl] at h
  have c : (k : ℝ) = s.card + sᶜ.card := by exact_mod_cast (by simp : k = s.card + sᶜ.card)
  have cw := congrArg (· * w) c
  simp only [add_mul] at cw
  exact abs_le.mpr ⟨by linarith [high sᶜ], by linarith [high s]⟩

end

end Conjectures.Bsd.TransHwSsHwFlatsEucSampleAux

open Conjectures.Bsd.TransHwSsHwFlatsEucSampleAux in
theorem Conjectures.Bsd.TransHwSsHwFlatsEucSample : (Conjectures.Bsd.TransHwSweetSpotV1.HwFlatsEucSampleCubeProp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ d h bit a b
    exact subadd h bit a b
  · intro G ι _ _ d h bit f s
    exact grid h bit f s
  · intro G _ _ k p bit e h a
    exact sample_cube p bit h a
  · intro G _ _ k p bit a w δ d0 edge diag s
    exact near_max p bit a d0 edge diag s

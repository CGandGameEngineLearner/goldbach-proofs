-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.GaloisMarks.Means
import GaussianModel.Foundations.Motives.GaloisMarks.StripProfiles
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {I : Type*}
  {w : ℕ} {δ e ε ξ P H H' : ℝ} {N X : L.Sub Unit}

def shares (N : L.Sub Unit) (x : I → L.Sub Unit) (t : Term I) : ℝ := (rk (t.eval fun i => x i ⊔ N) - rk N) / (1 - rk N)

def Light (H : ℝ) (N X : L.Sub Unit) : Prop := Tracks (H * (1 - rk N)) (X ⊔ N) fun v a => redAt v a X ⊔ redAt v a N

namespace Light

theorem mono (h : Light H N X) (l : H ≤ H') : Light H' N X := Tracks.le h (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_le_one N)))

theorem of_ht (x : Bdl X) (n : Bdl N) (l : ht X + ht N - ht (X ⊓ N) ≤ H * (1 - rk N)) : Light H N X :=
  ⟨Bdl.sup x n, (cost_lengthBound_sup x n).mono (by linarith) fun v _ a _ => by simp [dist_of_le ((redAt v a).sup_le X N)]⟩

theorem of_trimmed (x : Trimmed H X) (p : 0 ≤ H) (n : Bdl N) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x.bdl n <| by
  have := x.ht_sub_ht_inf_le_mul_exc n; grw [exc, rk_le_one (X ⊔ N)] at this; linarith

theorem of_indep (i : Indep X N) (x : Bdl X) (n : Bdl N) (k : ht X ≤ H) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x n <| by
  rw [i.ht_inf x n]; nlinarith [rk_le_one N, rk_nonneg X, ht_nonneg n]

theorem of_le (k : N ≤ X) (x : Bdl X) (l : ht X ≤ H * (1 - rk N)) : Light H N X := by
  simpa only [Light, sup_eq_left.2 k, fun v a => sup_eq_left.2 ((redAt v a).mono k)] using (Tracks.leaf x).le l

theorem tracks {x : I → L.Sub Unit} (h : ∀ i, Light H N (x i)) (t : Term I) :
    Tracks (t.size * (H * (1 - rk N))) (t.eval fun i => x i ⊔ N) fun v a => t.eval fun i => redAt v a (x i) ⊔ redAt v a N := by
  induction t with
  | leaf i => exact Tracks.le (h i) (by simp)
  | sup s t a b => exact (a.sup b).le (add_mul ..).ge
  | inf s t a b => exact (a.inf b).le (add_mul ..).ge

end Light

structure Short (w : ℕ) (δ e : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 10
  ge : (w : ℝ)⁻¹ ≤ δ
  thick : 0 < e
  thin : 2 * e ≤ w
  deep : (w : ℝ)⁻¹ ≤ e

theorem Short.fits (s : Short w δ e) : Fits w (δ * (1 + δ)) (e * (1 + δ)) := by obtain ⟨⟩ := s; constructor <;> nlinarith

abbrev Strips.Kb (A : Strips D G) (w : ℕ) (δ e ξ : ℝ) (g : G) := A.K w ξ (δ * (1 + δ)) (e * (1 + δ)) g

namespace Setup.BoundsData
variable {A : Setup D G} (h : A.BoundsData w) (s : Short w δ e) (f : Beyond (w ^ 5) P)
include h s f

omit [Locals L] [Fintype G] in
theorem window_mem : δ - δ ^ 2 ≤ (window D δ P).real univ ∧ (window D δ P).real univ ≤ δ + δ ^ 2 := by
  have := h.pos
  have : (((w : ℝ) ^ 5) ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← h.le_pow 5, ← inv_pow, s.ge]
  rw [real_window]; constructor <;> linarith [(h.pow 5).weight f s.pos.le le_rfl]

omit s [Locals L] in
theorem ae_fine : ∀ᵐ ω ∂window D δ P, log ω.1 ∈ Ico P (P + δ) ∧ A.Fine ω :=
  ae_window fun _ m => (Strips.ae_fine ((h.pow 5).far_good f m.1)).mono fun _ k => ⟨m, k⟩

omit f [Locals L] [Fintype G] in
theorem redLE_thick_K_Kp {ω : PrimePlace L} (o : A.Fine ω) (m : log ω.1 ∈ Ico P (P + δ)) (ξ g) {d} (p : 0 < d) (l : d ≤ e) :
    ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ (δ * (1 + δ)) (d + e * δ) g) (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) := by
  have := h.pos; have := s.thick; have := s.pos
  have a : (((w : ℝ) ^ 5) ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← h.le_pow 5, ← inv_pow, s.ge]
  have b : (((w : ℝ) ^ 5) ^ 5)⁻¹ ≤ e * δ := by grw [← s.ge, ← s.deep]; field_simp; exact (h.pow 23).one_le
  exact o.crosses g ⟨s.fits.pos, s.fits.le, by positivity, by linarith [s.fits.thin]⟩ (by positivity) p (by linarith) (by linarith [m.2]) (by linarith [m.1])

omit [Locals L] in
theorem negligible (x) : w ^ 12 * exp x / (e * exp x * exp P) / (Fintype.card G * cop G w) ≤ δ ^ 2 := by
  have := h.pos; have := s.thick
  unfold cop co
  grw [← s.ge, ← s.deep, ← show _ ≤ exp P from f]; field_simp; exact (h.pow 9).one_le

variable [Stepanov L]

end Setup.BoundsData
end GaussianFoundations.Motives.Marks

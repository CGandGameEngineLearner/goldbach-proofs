import Conjectures.TriangleLogSaving.Eg05.Profile
import Conjectures.TriangleLogSaving.Eg05.Overlap

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L K : ℕ} [NeZero L] {B : Oct Segment}
  {a : Core} {J : Finset ℕ} {f : Mark} {c C H : ℝ}

def volume (A F D E : ℕ) := (A:ℝ)*F*D*E
def Controlled (B : Oct Segment) (M W P L : ℕ) [NeZero L] (J : Finset ℕ)
    (f : Mark) (c : ℝ) :=
  ∀ k ∈ J, ∀ [NeZero k], ∀ a ∈ B.box.nodes, Profile B M W P L k a f c

lemma height_upper (s : Span M W) : height M ≤ (W:ℝ)^2 := by
  have h0 : (100:ℝ) ≤ W := by exact_mod_cast s.wide
  rw [height]
  nlinarith only [s.small_log,h0]

namespace Shape

variable (h : Shape B M W A F D E) (r : Level M P W) (l : Room M L)
  (b : AmpBudget C) (m : Moduli J K W)
include h

lemma unit_low : (M:ℝ)^6 ≤ W^6*unitVolume A F D E := by
  have h' := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h.a.low.le h.b.low.le)
      (Nat.pow_le_pow_left h.d.low.le 2)) (Nat.pow_le_pow_left h.e.low.le 2)
  unfold unitVolume
  have he : M^6 ≤ W^6*(A*F*D^2*E^2) := by convert h' using 1 <;> ring
  exact_mod_cast he

lemma volume_low : (M:ℝ)^4 ≤ W^4*volume A F D E := by
  have h' := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h.a.low.le h.b.low.le) h.d.low.le) h.e.low.le
  unfold volume
  have he : M^4 ≤ W^4*(A*F*D*E) := by convert h' using 1 <;> ring
  exact_mod_cast he

include r

lemma small_cost (hh : 0 ≤ H) (hm : H ≤ height M^2) :
    H^2*(P:ℝ)^596 ≤ unitVolume A F D E := by
  have hw := r.positive
  have h0 := pow_le_pow_left₀ (pos_height M).le (height_upper r.toSpan) 2
  have h1 := pow_le_pow_left₀ hh (hm.trans h0) 2
  have h2 : (W:ℝ)^14 ≤ P := by exact_mod_cast r.pow_le (by decide)
  apply le_of_mul_le_mul_left _ (pow_pos hw 6)
  apply le_trans _ h.unit_low
  rw [r.eq,← pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (P:ℝ)^596)
  rw [← pow_succ'] at h3
  exact le_trans (le_of_eq (by ring)) (h3.trans (r.powP (by decide)))

lemma node_total : ∑ a ∈ B.box.nodes, mass2 a ≤ 9*(A:ℝ)*F := by
  have e : (∑ a ∈ B.box.nodes, mass2 a) =
      (∑ a ∈ B.a.primes, mass a)*(∑ b ∈ B.b.primes, mass b) := by
    simp only [Oct.nodes,Oct.box,Oct.map,mass2,sum_product,← mul_sum,← sum_mul]
  rw [e]
  exact (mul_le_mul (h.a.total r) (h.b.total r) (sum_nonneg fun _ _ => mass_nonneg _)
    (by positivity)).trans_eq (by ring)

include m

lemma basic_control : Controlled B M W P L J plain 1 := by
  intro k hk _ a ha
  exact h.profile r (m.upper _ hk) ha

include l b

lemma beam_energy (ha : a ∈ B.box.nodes)
    (hc : 0 ≤ c) (hf : Controlled B M W P L J f c) :
    (K:ℝ)^2 * (∑ t ∈ mainTones M W L, ‖beam B.box J f a t‖^2) ≤
      (J.card:ℝ)^2 * costOne A F D E P L C c := by
  have hm (k) (hk : k ∈ J) :
      (K:ℝ)^2 * ∑ t ∈ mainTones M W L, ‖signal B.box f k a t‖^2 ≤
        costOne A F D E P L C c := by
    let _ : NeZero k := ⟨(m.prime _ hk).ne_zero⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_left (m.lower _ hk) 2) (by positivity))
      (h.signal_energy r l b ha (m.prime _ hk) (m.upper _ hk) hc (hf _ hk _ ha))
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => cs J
    (fun k => signal B.box f k a t)) (by positivity))
  rw [← mul_sum,sum_comm,mul_left_comm,mul_sum J]
  have hz := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hz
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (J.card:ℝ))).trans_eq (by ring)

lemma total_energy (hc : 0 ≤ c) (hf : Controlled B M W P L J f c) :
    (K:ℝ)^2 * power B.box J (mainTones M W L) f ≤
      (J.card:ℝ)^2 * (9*A*F) * (singularConstant C*c^2*unitVolume A F D E+P^596) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [power,← mul_div_assoc,div_le_iff₀ (by positivity)]
  simp only [← mul_sum]
  rw [mul_sum]
  have h0 (a) (ha : a ∈ B.box.nodes) := mul_le_mul_of_nonneg_left
    (h.beam_energy r l b m ha hc hf) (mass2_nonneg a)
  apply le_trans (b:=∑ a ∈ B.box.nodes, mass2 a * ((J.card:ℝ)^2*costOne A F D E P L C c))
  · exact sum_le_sum fun a ha => by rw [mul_left_comm]; exact h0 a ha
  rw [← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (h.node_total r)
    (by unfold costOne unitVolume singularConstant; positivity))
  unfold costOne
  exact le_of_eq (by ring)

theorem projection (hc : 0 ≤ c) (hf : Controlled B M W P L J f c)
    (hh : 0 ≤ H) (hm : H ≤ height M^2) :
    H^2 * ((K:ℝ)^2 * power B.box J (mainTones M W L) f) ≤
      (J.card:ℝ)^2 * (9*(singularConstant C*(H*c)^2+1)) * volume A F D E^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (h.total_energy r l b m hc hf) (sq_nonneg H))
  have he := mul_le_mul_of_nonneg_left (h.small_cost r hh hm)
    (by positivity : 0 ≤ (J.card:ℝ)^2 * (9*A*F))
  unfold volume
  unfold unitVolume at he ⊢
  linarith only [he]

end Shape
end EG05
end

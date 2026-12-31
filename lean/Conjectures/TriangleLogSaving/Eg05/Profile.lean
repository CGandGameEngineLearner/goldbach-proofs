import Conjectures.TriangleLogSaving.Eg05.Raw

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k : ℕ} [NeZero k] [NeZero L] {B : Oct Segment}
  {a : Core} {z : ℤ × ℤ} {u v : ZMod L} {f : Mark} {c C : ℝ}

def Profile (B : Oct Segment) (M W P L k : ℕ) [NeZero k] [NeZero L] (a : Core)
    (f : Mark) (c : ℝ) :=
  ∀ z ∈ offsets M W L, ∀ u v : ZMod (k*L),
    addOrderOf u ≤ k*W^101000 → addOrderOf v ≤ k*W^101000 →
    ‖raw B a k f (totalTone u v z)‖ ≤
      c * factor a u v * slab B (castTone (k*L) z) + (P:ℝ)^596

lemma Shape.profile (h : Shape B M W A F D E) (r : Level M P W) (hk : k ≤ W)
    (ha : a ∈ B.box.nodes) : Profile B M W P L k a plain 1 := by
  intro z hz u v hu hv
  rw [one_mul]
  exact (h.raw_bound r ha hz hu hv (r.q_bound hk)).trans (add_le_add le_rfl (r.powP (by decide)))

lemma Profile.signal_le (h : Profile B M W P L k a f c) (hc : 0 ≤ c)
    (hk : k.Prime) (ha : a ∈ B.box.nodes)
    (hu : u ∈ arcCenter W L) (hv : v ∈ arcCenter W L) (hz : z ∈ offsets M W L) :
    (k:ℝ)^2 * ‖signal B.box f k a (totalTone u v z)‖ ≤
      9*c*factor a u v*slab B (castTone (k*L) z) + (k:ℝ)^2*P^596 := by
  rw [signal_cover _ ha,norm_div,norm_pow,Complex.norm_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hk.ne_zero : (k:ℝ) ≠ 0))]
  have hx (r : ZMod k) := (cover_bound u r).trans (Nat.mul_le_mul_left k ((mem_centers _).mp hu))
  have hy (s : ZMod k) := (cover_bound v s).trans (Nat.mul_le_mul_left k ((mem_centers _).mp hv))
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans
    (sum_le_sum fun s _ => h _ hz _ _ (hx r) (hy s)))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_cover hk a u v) hc)
    (slab_nonneg B (castTone (k*L) z))
  exact (add_le_add he le_rfl).trans_eq (by ring)

lemma Profile.signal_sq (h : Profile B M W P L k a f c) (hc : 0 ≤ c)
    (hk : k.Prime) (ha : a ∈ B.box.nodes)
    (hu : u ∈ arcCenter W L) (hv : v ∈ arcCenter W L) (hz : z ∈ offsets M W L) :
    (k:ℝ)^4 * ‖signal B.box f k a (totalTone u v z)‖^2 ≤
      162*c^2*(factor a u v)^2*(slab B (castTone (k*L) z))^2 +
      2*(k:ℝ)^4*P^1192 := by
  have h0 := pow_le_pow_left₀ (by positivity) (h.signal_le hc hk ha hu hv hz) 2
  let x := 9*c*factor a u v*slab B (castTone (k*L) z)
  let y := (k:ℝ)^2*P^596
  have h1 : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith only [sq_nonneg (x-y)]
  rw [mul_pow,← pow_mul] at h0
  apply (h0.trans h1).trans_eq
  unfold x y
  ring

lemma Level.tones_eval {R : Type*} [AddCommMonoid R] (r : Level M P W)
    (f : Tone L → R) :
    ∑ t ∈ mainTones M W L, f t =
      ∑ u ∈ arcCenter W L, ∑ v ∈ arcCenter W L, ∑ z ∈ offsets M W L,
        f (totalTone u v z) := by
  rw [mainTones,sum_product,r.front_eval]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs =>
    enter [2,z]
    rw [r.front_eval]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by rw [offsets,sum_product] <;> rfl

lemma Level.tones_card (r : Level M P W) (l : Room M L) :
    ((mainTones M W L).card:ℝ)*P^600 ≤ (L:ℝ)^2*P^2 := by
  have hh := pow_le_pow_left₀ (by positivity) (r.front_card l) 2
  rw [r.eq,mul_pow,← pow_mul,← pow_mul,mul_pow] at hh
  rw [mainTones,card_product,Nat.cast_mul,← sq]
  exact hh

def unitVolume (A F D E : ℕ) := (A:ℝ)*F*D^2*E^2
def singularConstant (C : ℝ) := 162*11664*3*C^2

lemma Shape.singular (h : Shape B M W A F D E) (r : Level M P W)
    (ha : a ∈ B.box.nodes) (b : AmpBudget C) :
    ∑ u ∈ arcCenter W L, ∑ v ∈ arcCenter W L, factor a u v^2 ≤ 3*C^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  exact singular_sum b (fun _ hm he => r.cop_prime hm (he.trans (r.pow_le (by decide))) (h.a.sized ha))
    (fun _ hm he => r.cop_prime hm (he.trans (r.pow_le (by decide))) (h.b.sized hb))

lemma Shape.term_energy (h : Shape B M W A F D E) (r : Level M P W)
    (l : Room M L) (ha : a ∈ B.box.nodes) (b : AmpBudget C) (c : ℝ) :
    (∑ u ∈ arcCenter W L, ∑ v ∈ arcCenter W L, ∑ z ∈ offsets M W L,
      162*c^2*(factor a u v)^2*(slab B (castTone (k*L) z))^2) ≤
      (k:ℝ)^2*L^2*singularConstant C*c^2*unitVolume A F D E := by
  simp only [← mul_sum,← sum_mul]
  have h1 := h.singular (L:=L) r ha b
  have h2 := h.slab_energy (k:=k) r l
  rw [Nat.cast_mul] at h2
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 162*c^2))
    h2 (by positivity) (by positivity)).trans_eq
  unfold singularConstant unitVolume
  ring

lemma Level.tones_error (r : Level M P W) (l : Room M L) (hk : k ≤ W) :
    (∑ _u ∈ arcCenter W L, ∑ _v ∈ arcCenter W L, ∑ _z ∈ offsets M W L,
      2*(k:ℝ)^4*P^1192) ≤ (k:ℝ)^2*L^2*P^596 := by
  rw [← r.tones_eval (fun _ : Tone L => 2*(k:ℝ)^4*P^1192),sum_const,nsmul_eq_mul]
  have hk' : 2*(k:ℝ)^2 ≤ P^2 := by
    have hh : 2*(W:ℝ)^2 ≤ P :=
      (r.toSpan.absorb (show 2 < 3 by decide) (by norm_num)).trans
        (by exact_mod_cast r.pow_le (by decide))
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_left hk 2)
      (by norm_num : 0 ≤ (2:ℝ))).trans (hh.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) P))
  have hs := mul_le_mul (r.tones_card l) hk' (by positivity) (by positivity)
  convert mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (k:ℝ)^2*P^592) using 1 <;> ring

def costOne (A F D E P L : ℕ) (C c : ℝ) :=
  (L:ℝ)^2*(singularConstant C*c^2*unitVolume A F D E+P^596)

set_option maxRecDepth 4000 in
lemma Shape.signal_energy (h : Shape B M W A F D E) (r : Level M P W)
    (l : Room M L) (b : AmpBudget C) (ha : a ∈ B.box.nodes) (hk : k.Prime) (hw : k ≤ W)
    (hc : 0 ≤ c) (hf : Profile B M W P L k a f c) :
    (k:ℝ)^2 * (∑ t ∈ mainTones M W L, ‖signal B.box f k a t‖^2) ≤ costOne A F D E P L C c := by
  have hp := hk.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^2)
  rw [← mul_assoc,← pow_add,r.tones_eval,mul_sum]
  have he := sum_le_sum (s:=arcCenter W L) fun u hu => sum_le_sum (s:=arcCenter W L)
    fun v hv => sum_le_sum (s:=offsets M W L) fun z hz => hf.signal_sq hc hk ha hu hv hz
  simp only [← mul_sum,sum_add_distrib] at he
  rw [← mul_sum]
  apply he.trans
  have h1 := h.term_energy (k:=k) r l ha b c
  simp only [← mul_sum] at h1
  have h2 := r.tones_error l hw
  simp only [← mul_sum] at h2
  exact (add_le_add h1 h2).trans_eq (by unfold costOne; ring)

end EG05
end

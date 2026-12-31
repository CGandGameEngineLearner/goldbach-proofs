import Conjectures.TriangleLogSaving.Eg05.Offsets

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k : ℕ} [NeZero L] [NeZero k] {B : Oct Segment}
  {a : Core} {p : Twin}

def blockJ (p : Twin) : ℤ := (prod2 p.1:ℤ) + prod2 p.2 - (p.2.1:ℤ)*p.1.1
def restJ (p : Twin) : ℤ := (prod2 p.2:ℤ) - (p.2.1:ℤ)*p.1.1
def blockMass (p : Twin) : ℝ := mass p.1.1 * mass2 p.2
def blocks (B : Oct Segment) :=
  (B.d.primes ×ˢ B.g.base) ×ˢ (B.e.primes ×ˢ B.h.primes)
def flatBlock (B : Oct Segment) (p : Twin) (t : Tone L) : ℝ :=
  ‖flatWave B.f (prod2 p.1) t.1‖ * ‖flatWave B.c (prod2 p.2) t.2‖
def slab (B : Oct Segment) (t : Tone L) :=
  ∑ p ∈ blocks B, blockMass p * flatBlock B p t
def castTone (N : ℕ) (p : ℤ × ℤ) : Tone N := (castShift N p.1,castShift N p.2)
def offsets (M W L : ℕ) := shifts M W L ×ˢ shifts M W L

lemma blockMass_pos (p : Twin) : 0 ≤ blockMass p :=
  mul_nonneg (mass_nonneg _) (mass2_nonneg _)

lemma slab_nonneg (B : Oct Segment) (t : Tone L) : 0 ≤ slab B t :=
  sum_nonneg fun p _ => mul_nonneg (blockMass_pos p) (by unfold flatBlock; positivity)

lemma weighted_energy {α β : Type*} (S : Finset α) (T : Finset β)
    (w : α → ℝ) (f : α → β → ℂ) {X Y Z : ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (ht : ∑ x ∈ S, w x ≤ X)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hf : ∀ x ∈ S, Y * ∑ t ∈ T, ‖f x t‖^2 ≤ Z) :
    Y * ∑ t ∈ T, ‖∑ x ∈ S, (w x:ℂ) * f x t‖^2 ≤ X^2 * Z := by
  have hx : 0 ≤ X := (sum_nonneg hw).trans ht
  have hv (t) : ‖∑ x ∈ S, (w x:ℂ)*f x t‖^2 ≤ X * ∑ x ∈ S, w x * ‖f x t‖^2 := by
    have h (x) (hx : x ∈ S) : 1*‖(w x:ℂ)*f x t‖^2 ≤ 1*(w x*(w x*‖f x t‖^2)) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw x hx),mul_pow,sq (w x),
        mul_assoc]
    have hg (x) (hx : x ∈ S) := mul_nonneg (hw x hx) (sq_nonneg ‖f x t‖)
    have hc := cs_mixed S (by norm_num) (by norm_num) hw hg h
    rw [one_mul,one_mul] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right ht (sum_nonneg hg))
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hv t) hy)
  rw [← mul_sum,mul_left_comm Y,sum_comm,mul_sum]
  rw [sq,mul_assoc X]
  apply mul_le_mul_of_nonneg_left _ hx
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hz)
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf x hx) (hw x hx)

namespace Shape

variable (h : Shape B M W A F D E) (r : Level M P W)
include h

lemma x_span (hp : p ∈ blocks B) : D*E ≤ prod2 p.1 ∧ prod2 p.1 ≤ M^2 := by
  obtain ⟨hd,hg⟩ := mem_product.mp (mem_product.mp hp).1
  have hd' := (mem_filter.mp hd).1
  exact ⟨Nat.mul_le_mul (h.d.low_mem hd').le (h.g.low_mem hg).le,
    (Nat.mul_le_mul (h.d.high_mem hd').le (h.g.high_mem hg).le).trans_eq (sq _).symm⟩

lemma y_span (hp : p ∈ blocks B) : D*E ≤ prod2 p.2 ∧ prod2 p.2 ≤ M^2 := by
  obtain ⟨he,hh⟩ := mem_product.mp (mem_product.mp hp).2
  have he' := (mem_filter.mp he).1
  have hh' := (mem_filter.mp hh).1
  rw [mul_comm D E]
  exact ⟨Nat.mul_le_mul (h.e.low_mem he').le (h.h.low_mem hh').le,
    (Nat.mul_le_mul (h.e.high_mem he').le (h.h.high_mem hh').le).trans_eq (sq _).symm⟩

include r

lemma block_total : ∑ p ∈ blocks B, blockMass p ≤ 54*(D:ℝ)^2*E^2 := by
  have he : (∑ p ∈ blocks B, blockMass p) =
      ((∑ p ∈ B.d.primes, mass p) * B.g.base.card) *
      ((∑ p ∈ B.e.primes, mass p) * ∑ p ∈ B.h.primes, mass p) := by
    simp only [blocks,blockMass,mass2,sum_product,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul]
    ring
  rw [he]
  have hg : (B.g.base.card:ℝ) ≤ 2*E := by exact_mod_cast h.g.card
  apply le_trans (mul_le_mul (mul_le_mul (h.d.total r) hg (by positivity) (by positivity))
    (mul_le_mul (h.e.total r) (h.h.total r) (sum_nonneg fun _ _ => mass_nonneg _) (by positivity))
    (mul_nonneg (sum_nonneg fun _ _ => mass_nonneg _) (sum_nonneg fun _ _ => mass_nonneg _))
    (by positivity))
  exact le_of_eq (by ring)

lemma flatBlock_energy (l : Room M L) (hp : p ∈ blocks B) :
    ((D:ℝ)*E)^2 * (∑ z ∈ offsets M W L, flatBlock B p (castTone (k*L) z)^2) ≤
      4*((k*L:ℕ):ℝ)^2*A*F := by
  obtain ⟨hx,ux⟩ := h.x_span hp
  obtain ⟨hy,uy⟩ := h.y_span hp
  have ht := Nat.mul_pos h.d.pos h.e.pos
  have hf := r.flat_energy (k:=k) l h.f (ht.trans_le hx) ux
  have hc := r.flat_energy (k:=k) l h.c (ht.trans_le hy) uy
  have hf' := le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hx : (D:ℝ)*E ≤ prod2 p.1) (sum_nonneg fun _ _ => sq_nonneg _)) hf
  have hc' := le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hy : (D:ℝ)*E ≤ prod2 p.2) (sum_nonneg fun _ _ => sq_nonneg _)) hc
  simp only [offsets,sum_product,castTone,flatBlock,mul_pow,
    ← mul_sum,← sum_mul]
  convert mul_le_mul hf' hc' (by positivity) (by positivity) using 1 <;> ring

lemma slab_energy (l : Room M L) :
    ∑ z ∈ offsets M W L, slab B (castTone (k*L) z)^2 ≤
      11664*((k*L:ℕ):ℝ)^2*A*F*D^2*E^2 := by
  have heq (p) (hp : p ∈ blocks B) :
      ((D:ℝ)*E)^2 * (∑ z ∈ offsets M W L, ‖(flatBlock B p (castTone (k*L) z):ℂ)‖^2) ≤
        4*((k*L:ℕ):ℝ)^2*A*F := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using h.flatBlock_energy (k:=k) r l hp
  have hh := weighted_energy (blocks B) (offsets M W L) blockMass
    (fun p z => (flatBlock B p (castTone (k*L) z):ℂ)) (fun _ _ => blockMass_pos _)
    (h.block_total r) (sq_nonneg _) (by positivity) heq
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  have hd := h.d.pos
  have he := h.e.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((D:ℝ)*E)^2)
  exact hh.trans_eq (by ring)

end Shape
end EG05
end

import Conjectures.TriangleLogSaving.Da09.Pay

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

variable {Y N K D H : ℕ} {h U V : ℝ} {P : ℕ → ℝ}

private theorem arith {a b x y L t s q z : ℝ} (hl : 0 ≤ L) (hp : 0 < q)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hb : z ≤ 4*q) (m : ℕ)
    (h1 : |x-s*q*a| ≤ L*(q/L^m)) (h2 : |y-s*q*b| ≤ L*(q/L^m))
    (h3 : x-y ≤ t*(2*L)^3) :
    s*z*a - s*z*b ≤ t*(32*L^3)+2*L*(z/L^m) := by
  have ha := (abs_le.mp h1).1
  have hd := (abs_le.mp h2).2
  have hi := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ t * (2*L)^3 by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [div_eq_mul_inv] at ha hd ⊢
  linarith only [hi,mul_le_mul_of_nonneg_left ha hz,mul_le_mul_of_nonneg_left hd hz,
    mul_le_mul_of_nonneg_left h3 hz]

theorem billCut (g : Chain Y N K D h P) (hn : Fit Y N H) (hl : 100 ≤ log Y)
    (i : ℕ) (hi : i ≤ 2*K) (A B : Set ℕ) :
    sg N*h*Y*freq Y h (P i) A - sg N*h*Y*freq Y h (P (i+1)) B ≤
      cost Y N h (P i) (P (i+1)) A B * (32*(log Y)^3) + 2*log Y*(Y/(log Y)^H) := by
  obtain ⟨hu,hyu,_⟩ := g.sizes i (by omega)
  obtain ⟨hv,hyv,_⟩ := g.sizes (i+1) (by omega)
  obtain ⟨hm,hp⟩ := g.rect i hi
  have hx : (Y:ℝ)/8 ≤ P i * P (i+1) := by
    have hY : (Y:ℝ) ≤ N := by exact_mod_cast g.nearN
    linarith
  have hr : ((1+h)*P i)*((1+h)*P (i+1)) ≤ 2*(Y:ℝ)/3 := by
    have hN : (4:ℝ)*N ≤ 5*Y := by exact_mod_cast g.farN
    linarith
  have h1 := bill hn (by linarith) A g.pos g.tiny hu hv hyu hyv hx hr
  have h2 := bill hn (by linarith) B g.pos g.tiny hv hu hyv hyu
    (by rwa [mul_comm]) (by rwa [mul_comm])
  rw [mul_comm (P (i+1)) (P i)] at h2
  have h3 := pay g.big g.farN h (P i) (P (i+1)) A B
  apply arith (by linarith) (mul_pos (by linarith : 0 < P i) (by linarith : 0 < P (i+1)))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ H h1 h2 h3
  have hY : (Y:ℝ) ≤ N := by exact_mod_cast g.nearN
  linarith

end Lad

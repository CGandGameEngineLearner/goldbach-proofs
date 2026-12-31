import Conjectures.TriangleLogSaving.Eg05.GateOrder

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k Q : ℕ} [NeZero L] [NeZero k] {B : Oct Segment}
  {o : Seat} {T U : Finset ℕ} {a : Core} {p : Twin} {i j : ℕ}
  {z : ℤ × ℤ} {u v : ZMod (k*L)}

namespace Seat

lemma lin₁ (o : Seat) (a : Core) (p : Twin) (j : ℕ) :
    LinearCell (fun i => o.order (cell a p i j)) := by
  cases o
  · exact linear_f a p j
  · exact linear_h a p.2.1 p.2.2 j p.1
  · exact linear_f a ((p.1.1,j),p.2) p.1.2
  · exact linear_h a p.2.1 p.2.2 p.1.2 (p.1.1,j)

lemma lin₂ (o : Seat) (a : Core) (p : Twin) (i : ℕ) :
    LinearCell (fun j => o.order (cell a p i j)) := by
  cases o
  · exact linear_c a p i
  · exact linear_c a (p.1,(p.2.1,i)) p.2.2
  · exact linear_g a p.1.1 i p.1.2 p.2
  · exact linear_g a p.1.1 p.2.2 p.1.2 (p.2.1,i)

lemma slow₁ (h : Window B M W) (ha : a ∈ B.box.nodes)
    (hp : p ∈ (o.order B).panels) (hj : j ∈ (o.order B).c.primes) :
    SlowCell M (fun i => o.order (cell a p i j)) := by
  have g := h.order o
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hd : p.1.1 ≤ M := g.d.hi (mem_product.mp hx).1
  have hg : p.1.2 ≤ M := g.g.hi (mem_product.mp hx).2
  have he : p.2.1 ≤ M := g.e.hi (mem_product.mp hy).1
  have h1 : a.1 ≤ M := h.a.hi (mem_product.mp ha).1
  have h2 : a.2 ≤ M := h.b.hi (mem_product.mp ha).2
  have h3 := g.c.hi hj
  cases o
  · exact slow_f a j (p:=p) ((Nat.mul_le_mul hd hg).trans_eq (sq _).symm)
  · exact slow_h (M:=M) (a:=a) (c:=j) (e:=p.2.1) p.2.2 p.1 h1 h2 he h3
  · exact slow_f a p.1.2 (p:=((p.1.1,j),p.2)) ((Nat.mul_le_mul hd h3).trans_eq (sq _).symm)
  · exact slow_h (M:=M) (a:=a) (c:=p.1.2) (e:=p.2.1) p.2.2 (p.1.1,j) h1 h2 he hg

lemma slow₂ (h : Window B M W) (ha : a ∈ B.box.nodes)
    (hp : p ∈ (o.order B).panels) (hi : i ∈ (o.order B).f.primes) :
    SlowCell M (fun j => o.order (cell a p i j)) := by
  have g := h.order o
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hd : p.1.1 ≤ M := g.d.hi (mem_product.mp hx).1
  have he : p.2.1 ≤ M := g.e.hi (mem_product.mp hy).1
  have hh : p.2.2 ≤ M := g.h.hi (mem_product.mp hy).2
  have h1 : a.1 ≤ M := h.a.hi (mem_product.mp ha).1
  have h2 : a.2 ≤ M := h.b.hi (mem_product.mp ha).2
  have h3 := g.f.hi hi
  cases o
  · exact slow_c a i (p:=p) ((Nat.mul_le_mul he hh).trans_eq (sq _).symm)
  · exact slow_c a p.2.2 (p:=(p.1,(p.2.1,i))) ((Nat.mul_le_mul he h3).trans_eq (sq _).symm)
  · exact slow_g (M:=M) (a:=a) (d:=p.1.1) (f:=i) p.1.2 p.2 h1 h2 hd h3
  · exact slow_g (M:=M) (a:=a) (d:=p.1.1) (f:=p.2.2) p.1.2 (p.2.1,i) h1 h2 hd hh

variable (h : Window B M W) (r : Level M P W) (hr : Ready (o.turn B.box) M W)
  (s : Sieve T P) (g : Sieve U P)
include h r hr s g

lemma mark_matrix (ha : a ∈ B.box.nodes) (hp : p ∈ (o.order B).panels)
    (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q) (hq : Q^2 ≤ P)
    (hz : z ∈ offsets M W L) :
    ‖matrixMean (o.order B).f (o.order B).c (o.firstGate T a p) (o.secondGate U a p)
        (o.spin a p (totalTone u v z)) -
      ((rho T*rho U:ℝ):ℂ)*matrixMean (o.order B).f (o.order B).c (fun _ => 1)
        (fun _ => 1) (o.spin a p (totalTone u v z))‖ ≤ (P:ℝ)^193 := by
  obtain ⟨X,hx⟩ := (h.order o).f
  obtain ⟨Y,hy⟩ := (h.order o).c
  rcases (o.order B).c.primes.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [matrixMean,he]
  have hg (i) (hi : i ∈ (o.order B).f.primes) : |o.firstGate T a p i| ≤ 10000 := by
    rw [abs_of_nonneg (show 0 ≤ o.firstGate T a p i from gate_nonneg _ _ _ _)]
    exact first_le s r hr (cell_mem ha hp hi hj)
  apply matrix_estimate r hx hy hg (by rw [abs_of_nonneg (rho_nonneg _)]; exact g.small)
  · exact fun j hj => s.gated_pulse r hx hu hv hq hz (lin₁ o a p j) (slow₁ h ha hp hj)
  · exact fun i hi => g.gated_pulse r hy hu hv hq hz (lin₂ o a p i) (slow₂ h ha hp hi)

lemma raw_diff (ha : a ∈ B.box.nodes)
    (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q) (hq : Q^2 ≤ P)
    (hz : z ∈ offsets M W L) :
    ‖raw B a k (o.mark T U) (totalTone u v z) -
      ((rho T*rho U:ℝ):ℂ)*raw B a k plain (totalTone u v z)‖ ≤ (P:ℝ)^594 := by
  rw [o.raw_mark,o.raw_plain,mul_sum,← sum_sub_distrib]
  apply le_trans (b:=∑ p ∈ (o.order B).panels, panelMass p*(P:ℝ)^193)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    rw [mul_left_comm ((rho T*rho U:ℝ):ℂ),← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (panelMass_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mark_matrix h r hr s g ha hp hu hv hq hz) (panelMass_nonneg _)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right ((h.order o).panel_bound r) (by positivity)).trans_eq (by ring)

end Seat

lemma Shape.mark_profile (h : Shape B M W A F D E) (r : Level M P W)
    (hr : Ready (o.turn B.box) M W) (s : Sieve T P) (g : Sieve U P)
    (hk : k ≤ W) (ha : a ∈ B.box.nodes) :
    Profile B M W P L k a (o.mark T U) (rho T*rho U) := by
  intro z hz u v hu hv
  have h1 := Seat.raw_diff h.window r hr s g ha hu hv (r.q_bound hk) hz
  have h2 := h.raw_bound r ha hz hu hv (r.q_bound hk)
  have hn := mul_nonneg (rho_nonneg T) (rho_nonneg U)
  have hc : rho T*rho U ≤ 1 := (mul_le_mul s.small g.small (rho_nonneg _) zero_le_one).trans_eq
    (one_mul _)
  apply (norm_le_norm_sub_add _ _).trans (add_le_add h1 le_rfl |>.trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hn))
  rw [mul_add,add_left_comm,← mul_assoc]
  refine add_le_add le_rfl ?_
  have hh : rho T*rho U*(P:ℝ)^570 ≤ P^594 :=
    (mul_le_of_le_one_left (by positivity) hc).trans (r.powP (by decide))
  exact (add_le_add le_rfl hh).trans (by rw [← two_mul]; exact r.grow (by decide) (by norm_num))

lemma Shape.mark_control (h : Shape B M W A F D E) (r : Level M P W)
    (hr : Ready (o.turn B.box) M W) (s : Sieve T P) (g : Sieve U P)
    {J : Finset ℕ} {K : ℕ} (m : Moduli J K W) :
    Controlled B M W P L J (o.mark T U) (rho T*rho U) := by
  intro k hk _ a ha
  exact h.mark_profile r hr s g (m.upper _ hk) ha

end EG05
end

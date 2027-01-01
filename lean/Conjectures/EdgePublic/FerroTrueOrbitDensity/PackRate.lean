import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackResidual
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseCone

noncomputable section
namespace FTOD.Pack
open Finset
open scoped Classical Matrix.Norms.L2Operator

variable {Ω J n : Type} [Fintype Ω] [Fintype n] [DecidableEq n]

/-- Compression into the local box is allowed to change a pulse by κ in
operator norm. This error is charged before the Bernoulli activation. -/
theorem budget_of_close (μ : Draw Ω) (Y D : Ω → Mat n) (Q : Mat n)
    {κ u : ℝ} (hk : κ ≤ 1) (hu : ‖Q‖ ≤ u)
    (hD : ∀ i, ‖D i‖ ≤ 1) (hc : ∀ i, ‖D i-Y i‖ ≤ κ)
    (hl : (∑ i, μ.w i * ‖Y i‖^2) ≤ κ) (hm : ‖(∑ i, μ.w i • Y i) - Q‖ ≤ κ) :
    Budget μ D Q (4*κ) u := by
  have nn := (norm_nonneg _).trans hm
  refine ⟨hD,?_,?_,hu⟩
  · have he (i : Ω) : ‖D i‖^2 ≤ 2*‖Y i‖^2+2*κ := by
      have hh : ‖D i‖ ≤ κ + ‖Y i‖ := by
        have hh := norm_add_le (D i - Y i) (Y i)
        rw [sub_add_cancel] at hh
        exact hh.trans (add_le_add (hc i) le_rfl)
      have hi := pow_le_pow_left₀ (norm_nonneg _) hh 2
      nlinarith [sq_nonneg (κ-‖Y i‖)]
    calc
      _ ≤ ∑ i, μ.w i * (2*‖Y i‖^2+2*κ) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (μ.nn i)
      _ = 2*(∑ i, μ.w i*‖Y i‖^2)+2*κ := by
        simp only [mul_add,sum_add_distrib,mul_left_comm (μ.w _) 2,← Finset.mul_sum,
          ← Finset.sum_mul,μ.prob,one_mul]
      _ ≤ _ := by linarith only [hl]
  · have he : ‖(∑ i, μ.w i • D i) - (∑ i, μ.w i • Y i)‖ ≤ κ := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i, μ.w i * κ := by
          refine sum_le_sum fun i _ => ?_
          rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (μ.nn i)]
          exact mul_le_mul_of_nonneg_left (hc i) (μ.nn i)
        _ = _ := by rw [← sum_mul,μ.prob,one_mul]
    have hh := norm_add_le ((∑ i, μ.w i • D i) - (∑ i, μ.w i • Y i))
      ((∑ i, μ.w i • Y i) - Q)
    rw [sub_add_sub_cancel] at hh
    exact hh.trans (by linarith only [he,hm,nn])

section Projection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {v : E} {ε : ℝ} (m : Pulse.Mixture S v ε)

def drawOf : letI := m.index; Draw m.ι :=
  letI := m.index
  ⟨m.w,m.nn,m.prob⟩

theorem projected_budget (F : E →ₗ[ℝ] Mat n) (hf : ∀ x, ‖F x‖ ≤ ‖x‖)
    (D : m.ι → Mat n) (Q : Mat n) (hq : F (m.δ • v) = Q)
    {u : ℝ} (hu : ‖Q‖ ≤ u) (he : m.δ*ε ≤ 1)
    (hD : ∀ i, ‖D i‖ ≤ 1) (hc : ∀ i, ‖D i-F (m.u i)‖ ≤ m.δ*ε) :
    letI := m.index
    Budget (drawOf m) D Q (4*(m.δ*ε)) u := by
  let _ := m.index
  refine budget_of_close (drawOf m) (fun i => F (m.u i)) D Q he hu hD hc ?_ ?_
  · exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf (m.u i)) 2) (m.nn _)) m.loss.le
  · have hh := (hf _).trans m.bias.le
    rw [map_sub,map_sum,hq] at hh
    simp only [map_smul] at hh
    exact hh

end Projection

end FTOD.Pack

end

noncomputable section
namespace FTOD.Pack
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

def scaleCost (N : ℝ) := 5000 * (1+N^2)

theorem scaleCost_one (N : ℝ) : 1 ≤ scaleCost N := by
  unfold scaleCost
  nlinarith [sq_nonneg N]

structure Rates (ρ u v δ ε N : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ ε
  tiny : scaleCost N * ε ≤ 1
  nn : 0 ≤ N
  bias : ρ = 4*(δ*ε)
  bound : u = δ*N
  tail : 0 ≤ v
  close : v ≤ δ*ε

namespace Rates
variable {ρ u v δ ε N : ℝ} (h : Rates ρ u v δ ε N)
include h

theorem eps_le : ε ≤ 1 :=
  (le_mul_of_one_le_left (h.pos.le.trans h.small) (scaleCost_one N)).trans h.tiny

theorem kappa : δ*ε ≤ 1 :=
  (mul_le_of_le_one_right h.pos.le h.eps_le).trans (h.small.trans h.eps_le)

theorem rho_nn : 0 ≤ ρ := by
  rw [h.bias]
  exact mul_nonneg (by norm_num) (mul_nonneg h.pos.le (h.pos.le.trans h.small))

theorem u_nn : 0 ≤ u := h.bound.ge.trans' (mul_nonneg h.pos.le h.nn)

theorem tiny_u : u ≤ 1/12 := by
  have hk : 12*N ≤ scaleCost N := by
    unfold scaleCost
    nlinarith [sq_nonneg (N-1),sq_nonneg N]
  rw [h.bound]
  linarith only [h.tiny,mul_le_mul_of_nonneg_left h.small h.nn,
    mul_le_mul_of_nonneg_right hk (h.pos.le.trans h.small)]

theorem rate_cost : rate ρ u + 4*v ≤ 1000*(1+N^2)*(δ*ε) := by
  unfold rate
  rw [h.bias,h.bound]
  have he := mul_nonneg h.pos.le (h.pos.le.trans h.small)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.small h.pos.le)
    (sq_nonneg N)
  linarith only [h.close,he,ht,mul_nonneg he (sq_nonneg N)]

theorem tol : rate ρ u + 4*v + 4*u ≤ 1 := by
  have ht := mul_le_mul_of_nonneg_left h.tiny h.pos.le
  unfold scaleCost at ht
  linarith only [h.rate_cost,h.tiny_u,h.small,h.eps_le,ht]

theorem pay {p : ℝ} (hp : 0 ≤ p) (d : ℕ) (hd : d*p ≤ δ*ε) :
    p*(rate ρ u+4*v) + p*(rate ρ u+4*v + 4*u)^2 + 108*d*p^2 ≤
      p*δ*(scaleCost N*ε) := by
  have hc : 0 ≤ rate ρ u + 4*v := by
    have hr := h.rho_nn
    have hv := h.tail
    unfold rate
    positivity
  have hu : (rate ρ u + 4*v)^2 ≤ rate ρ u + 4*v :=
    pow_le_of_le_one hc (by linarith only [h.tol,h.u_nn]) (by decide)
  have hq : u^2 ≤ N^2 * (δ*ε) := by
    rw [h.bound,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_left h.small h.pos.le)
      (sq_nonneg _)
  have hz := mul_nonneg h.pos.le (h.pos.le.trans h.small)
  have he : rate ρ u+4*v+(rate ρ u+4*v+4*u)^2+108*(d*p) ≤ δ*(scaleCost N*ε) := by
    unfold scaleCost
    linarith only [hd,h.rate_cost,hu,hq,sq_nonneg (rate ρ u+4*v-4*u),hz,
      mul_nonneg (sq_nonneg N) hz]
  linarith only [mul_le_mul_of_nonneg_left he hp]

end Rates

namespace Network
variable {Ω J n : Type} [Fintype Ω] [DecidableEq J] [Fintype n] [DecidableEq n]
  (b : Network J Ω n) {δ ε N : ℝ}

theorem valid_of_plan (h : Rates b.ρ b.u b.v δ ε N)
    (hb : ∀ i, Budget b.draw (b.D i) (b.Q i) b.ρ b.u)
    (hs : ∀ i, (b.Q i)ᵀ = b.Q i) (hc : ∀ i j, Commute (b.Q i) (b.Q j))
    (hd : ∀ i j, i ≠ j → j ∉ b.graph.nbr i → ∀ a, Commute (b.Q i) (b.D j a))
    (hp : b.Planned) : b.Valid :=
  ⟨h.rho_nn,h.u_nn,h.tail,h.tiny_u,h.tol,hb,hs,hc,hd,b.planned_compare hp h.tail⟩

omit [DecidableEq J] [Fintype n] [DecidableEq n] in
theorem loss_cap (h : Rates b.ρ b.u b.v δ ε N) {p : ℝ} (hp : 0 ≤ p)
    (S : Finset J) (d : ℕ) (hd : d*p ≤ δ*ε) :
    b.loss S d p ≤ S.card * (p*δ*(scaleCost N*ε)) :=
  mul_le_mul_of_nonneg_left (h.pay hp d hd) (Nat.cast_nonneg _)

omit [DecidableEq J] [Fintype n] [DecidableEq n] in
theorem scaled_loss (h : Rates b.ρ b.u b.v δ ε N) {p : ℝ} (hp : 0 < p)
    (S : Finset J) (d : ℕ) (hd : d*p ≤ δ*ε) {V : ℝ} (hv : 0 < V)
    (hm : (S.card:ℝ) ≤ V) :
    b.loss S d p / (2*p*δ*V) ≤ scaleCost N*ε := by
  have he := h.pos
  rw [div_le_iff₀ (by positivity)]
  refine (b.loss_cap h hp.le S d hd).trans ?_
  have hz := he.trans_le h.small
  have hn := zero_le_one.trans (scaleCost_one N)
  exact (mul_le_mul_of_nonneg_right (hm.trans (show V ≤ 2*V by linarith)) (by positivity)).trans_eq
    (by ring)

end Network
end FTOD.Pack

end

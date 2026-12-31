import Conjectures.TriangleLogSaving.Gi02.Terms
import Conjectures.TriangleLogSaving.Gi02.Frozen
import Conjectures.TriangleLogSaving.Gi02.Block
import Conjectures.TriangleLogSaving.Gi02.Caps
import Conjectures.TriangleLogSaving.Gi02.Order

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PhaseWin

open scoped Topology

def budget (P C B c : ℝ) := 1000*B*(1+P) + 4*C*P*(1+|c|)

private theorem sumCost {D : Finset ℕ} {x : ℕ} {t θ c B P C : ℝ} {a : ℕ → ℝ}
    (hx : 1024 ≤ x) (ht : 1 ≤ t) (hl : t^8 = log x)
    (hD : D ⊆ Ico x (2*x)) (ha : ∀ n ∈ D, |a n-θ| * x ≤ 1)
    (e : ℕ → ℕ) (he : pause x D e) (hs : ((D.image e).card:ℝ) ≤ 4*t^4)
    (htw : (wh x:ℝ)*t^4 ≤ 2*x)
    (p : 0 < P) (hp : ((primes x).card:ℝ)*log x ≤ P*x) (hn : narrow x P)
    (hc : 0 < C) (U : Finset (ℕ × ℕ)) (hu : (U.card:ℝ)*log x ≤ C*x)
    (S T : ℕ → Finset (ℕ × ℕ))
    (hS : order x S ∧ ∀ n ∈ Ico x (2*x), S n ⊆ U)
    (hT : order x T ∧ ∀ n ∈ Ico x (2*x), T n ⊆ U)
    (hb : 0 < B) (hw : ∀ n ∈ Ico x (2*x), Even n → ok B c S T n) :
    (∑ n ∈ D, diffAt S T c n (a n))*t^20 ≤
      budget P C B c*x*(Real.sqrt ((D.card:ℝ)*x)*t^2 + x) := by
  have tp : 0 < t := by linarith
  have hf := frozen (c := c) hx ht hl hD ha e he hs p hp S T hS.1 hT.1 hb hw
  let w (s : ℕ → Finset (ℕ × ℕ)) (m n : ℕ) := mass (gate (s m) n) (a n)
  let V (s : ℕ → Finset (ℕ × ℕ)) (n : ℕ) := ‖w s n n - w s (e n) n‖
  have var (s : ℕ → Finset (ℕ × ℕ)) (ho : order x s ∧ ∀ n ∈ Ico x (2*x), s n ⊆ U) :
      (∑ n ∈ D, V s n)*t^20 ≤ 4*C*P*x*x := by
    have h := varying hn p hD ho.1 he a U ho.2
    rw [← hl] at h hu
    calc
      _ = (∑ n ∈ D, V s n)*t^8*(t^8*t^4) := by ring
      _ ≤ U.card*(2*P*wh x)*(t^8*t^4) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (U.card*t^8)*(2*P)*((wh x:ℝ)*t^4) := by ring
      _ ≤ (C*x)*(2*P)*(2*x) := by gcongr
      _ = _ := by ring
  have localB (n : ℕ) : diffAt S T c n (a n) ≤
      ‖w S (e n) n - (c:ℂ)*w T (e n) n‖ + V S n + |c| * V T n := by
    change ‖w S n n - (c:ℂ)*w T n n‖ ≤ _
    rw [show w S n n - (c:ℂ)*w T n n =
      (w S (e n) n - (c:ℂ)*w T (e n) n) + (w S n n - w S (e n) n) -
        (c:ℂ)*(w T n n - w T (e n) n) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (norm_add_le _ _) le_rfl
  refine (mul_le_mul_of_nonneg_right (sum_le_sum (s := D) fun n _ => localB n)
    (by positivity)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,add_mul,add_mul]
  have hh : (∑ n ∈ D, ‖w S (e n) n - (c:ℂ)*w T (e n) n‖)*t^20 ≤
      1000*B*(1+P)*x*Real.sqrt ((D.card:ℝ)*x)*t^2 := by
    rw [show (20:ℕ) = 18 + 2 by decide, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf (sq_nonneg t)
  unfold budget
  linarith only [hh,var S hS,mul_le_mul_of_nonneg_left (var T hT) (abs_nonneg c),
    (show 0 ≤ 1000*B*(1+P)*x*x by positivity),
    (show 0 ≤ 4*C*P*(1+|c|)*x*(Real.sqrt ((D.card:ℝ)*x)*t^2) by positivity)]


theorem move (c d e : ℝ) (h : before c d e) : after c d e := by
  obtain ⟨B,hB,hA⟩ := h
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp hA
  obtain ⟨P,hP,hp⟩ := shortP
  obtain ⟨C,hC,hc⟩ := ordered
  let F := budget P C B c + budget P C B d + budget P C B e
  have hF : 0 < F := by unfold F budget; positivity
  obtain ⟨K,hK,hbound⟩ := caps F hF
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,hc,powers,eventually_ge_atTop 1024,eventually_ge_atTop n₀]
    with x hp' hc' hw hx hx'
  obtain ⟨U,hu,hU⟩ := hc'
  obtain ⟨t,ht,hl,h17,h2⟩ := hw
  intro θ D
  have hD (n : ℕ) (hn : n ∈ D) : n ∈ Ico x (2*x) ∧ Even n :=
    mem_filter.mp (mem_filter.mp hn).1
  have sub : D ⊆ Ico x (2*x) := fun n h => (hD n h).1
  have hwit (n : ℕ) (hn : n ∈ D) :
      ∃ a : ℝ, |a-θ| * (x:ℝ) ≤ 1 ∧ (x:ℝ) < allThree c d e n a * t^17 := by
    rw [← h17]
    exact (mem_filter.mp hn).2
  choose! a ha hw using hwit
  obtain ⟨m,hm,hb,htw⟩ := block hx ht hl hD
  have hs := hU single (.inl rfl)
  have he := hU early (.inr (.inl rfl))
  have ht' := hU late (.inr (.inr (.inl rfl)))
  have hc'' := hU comp (.inr (.inr (.inr rfl)))
  have lim (n : ℕ) (h : n ∈ Ico x (2*x)) (he : Even n) :=
    hn n (hx'.trans (mem_Ico.mp h).1) he
  have h1 := sumCost (c := c) hx ht hl sub ha m hm hb htw hP hp'.1 hp'.2 hC U hu
    late early ht' he hB (fun n h he => (lim n h he).1)
  have h3 := sumCost (c := d) hx ht hl sub ha m hm hb htw hP hp'.1 hp'.2 hC U hu
    comp early hc'' he hB (fun n h he => (lim n h he).2.1)
  have h4 := sumCost (c := e) hx ht hl sub ha m hm hb htw hP hp'.1 hp'.2 hC U hu
    early single he hs hB (fun n h he => (lim n h he).2.2)
  rw [h2]
  refine hbound _ _ _ (Nat.cast_nonneg _) (by positivity) ht ?_
  have h5 := sum_le_sum (s := D) fun n h =>
    mul_le_mul_of_nonneg_right (hw n h).le (by positivity : (0:ℝ) ≤ t^3)
  rw [sum_const,nsmul_eq_mul] at h5
  have h6 : (D.card:ℝ)*x*t^3 ≤ (∑ n ∈ D, allThree c d e n (a n))*t^20 := by
    rw [show (20:ℕ)=17+3 by decide,pow_add,←mul_assoc, sum_mul,sum_mul]
    simpa only [mul_assoc] using h5
  unfold allThree at h6
  rw [sum_add_distrib,sum_add_distrib] at h6
  unfold F
  linarith only [h1,h3,h4,h6]

end PhaseWin

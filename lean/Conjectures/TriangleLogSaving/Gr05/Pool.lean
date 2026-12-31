import Conjectures.TriangleLogSaving.Gr05.Gather
import Conjectures.TriangleLogSaving.Gr05.Abel

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private lemma unitDensity (N : ℕ) :
    ok N 1 0 ∧ cash N * den (ban N 1) = 1 := by
  have h (p) (hp : p ∈ (Y N).primesLE) : ¬p ∣ 1 :=
    (Nat.mem_primesLE.mp hp).2.not_dvd_one
  have he : ban N 1 = (Y N).primesLE := filter_true_of_mem h
  refine ⟨fun p hp hd => (h p hp hd).elim, ?_⟩
  rw [he, cash, den, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h1 : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  have h2 : 0 < (p:ℝ)-1 := by linarith
  field_simp

private lemma poolError {N k : ℕ} (g : Bank N k) :
    ((N:ℝ)/(level N)^250 + rack N * (rack N)^1200) * cash N ≤ N := by
  have hl := g.lp
  have hr := g.rp
  have hc : 2*cash N ≤ (level N)^2 := by nlinarith [g.lg,g.price.2]
  have h1 := hc.trans (pow_le_pow_right₀ g.l (by decide : 2 ≤ 250))
  have h2 := hc.trans (pow_le_pow_left₀ hl.le g.r 2)
  rw [add_mul]
  have e1 : (N:ℝ)/(level N)^250 * cash N ≤ N/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc, mul_comm (cash N)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : rack N * (rack N)^1200 * cash N ≤ (N:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num), mul_assoc _ (cash N), mul_comm (cash N)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ rack N * (rack N)^1200)).trans ?_
    rw [← pow_succ', ← pow_add]
    exact g.budget (by decide)
  exact (add_le_add e1 e2).trans_eq (by ring)

theorem pool : ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, a * root N ≤ cash N ∧
    a * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N := by
  obtain ⟨a,ha,hp⟩ := price
  refine ⟨a,ha,?_⟩
  filter_upwards [bank, hp, abel] with N hB hc hab
  obtain ⟨k,g⟩ := hB
  refine ⟨hc.1,?_⟩
  have hr := g.l.trans g.r
  have hr0 := g.rp
  let Z := ∑ z ∈ cent N, wave 0 z
  have h := sieveBox (l:=13*N) (h:=15*N) (d:=1) (b:=0) g le_rfl (by decide)
    (by rw [Nat.cast_one]; exact one_le_pow₀ hr) 0 Z ((rack N)^1200)
    (room_wave g.np le_rfl) (by positivity) (by
      intro t b ht ht'
      rw [one_mul]
      exact (hab 0 (by rw [abs_zero,mul_zero]; positivity) _ _ le_rfl le_rfl t b ht
        (ht'.trans (le_self_pow₀ hr (by decide : (505:ℕ) ≠ 0)))).1)
  obtain ⟨ho,hd⟩ := unitDensity N
  have e : box (13*N) (15*N) 1 0 = cent N := by simp [box,cent,Nat.mod_one]
  have ew (z : ℕ) : wave 0 z = 1 := by simp [wave]
  rw [ite_eq_left ho,e] at h
  simp only [Z,ew,sum_const,nsmul_eq_mul,mul_one,Nat.cast_one,div_one,one_mul] at h
  have hh : |(((cent N).filter (clean N)).card:ℝ) - (cent N).card * den (ban N 1)| ≤
      (N:ℝ)/(level N)^250 + rack N * (rack N)^1200 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact h
  have hh' := (mul_le_mul_of_nonneg_right (neg_le_abs _ |>.trans hh) g.price.1.le).trans
    (poolError g)
  rw [neg_sub,sub_mul,mul_assoc, mul_comm (den _),hd,mul_one] at hh'
  have hsize : 2*(N:ℝ) ≤ (cent N).card := by
    exact_mod_cast (show 2*N ≤ (cent N).card by rw [cent,Nat.card_Icc]; omega)
  have lower : (N:ℝ) ≤ (((cent N).filter (clean N)).card:ℝ) * cash N := by linarith
  have he : (∑ z ∈ cent N, rough N z) = (((cent N).filter (clean N)).card:ℝ) := by
    simp [rough]
  rw [he,mul_comm a]
  refine (mul_le_mul_of_nonneg_right lower ha.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hc.2.1) (by positivity)

end Crown

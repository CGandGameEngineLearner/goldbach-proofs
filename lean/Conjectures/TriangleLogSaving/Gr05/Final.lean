import Conjectures.TriangleLogSaving.Gr05.Transfer
import Conjectures.TriangleLogSaving.Gr05.Euler
import Conjectures.TriangleLogSaving.Gr05.Outer
import Conjectures.TriangleLogSaving.Gr05.Pool

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


private lemma priceAll {N k q d : ℕ} (g : Bank N k) (hq : 0 < q) (hd : 0 < d)
    (D : ℝ) (hdq : (q:ℝ)*D ≤ (rack N)^9980) :
    20*(N:ℝ)*(1/((d:ℝ)*(level N)^200)) +
        q*((N:ℝ)/(((d*q:ℕ):ℝ)*(level N)^200) + (rack N)^3*D) ≤
      ((N:ℝ)/(level N)^100)/d + (rack N)^9990 := by
  have hl := g.lp
  have hr := g.rp
  rw [mul_add (q:ℝ), ← add_assoc, Nat.cast_mul]
  apply add_le_add
  · calc
      _ = 21*(N:ℝ)/((level N)^200*d) := by field_simp; ring
      _ ≤ _ := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hj : 21 ≤ (level N)^100 :=
          le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide : (100:ℕ) ≠ 0))
        calc
          _ = (N:ℝ)*(21*((level N)^100*d)) := by ring
          _ ≤ (N:ℝ)*((level N)^100*((level N)^100*d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity)
          _ = _ := by rw [← mul_assoc ((level N)^100),← pow_add]
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hdq (by positivity : 0 ≤ (rack N)^3)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (g.l.trans g.r) (by decide)

theorem uniform : ∀ᶠ N : ℕ in atTop, Uniform N := by
  filter_upwards [bank, outer, transfer, euler] with N hN ho htr he
  obtain ⟨k,g⟩ := hN
  refine ho k g ?_
  intro l h hl hh α d x hd hd' hs
  obtain ⟨q,a,β,D,Z,hq,hq',hα,hD,hDq,hz,hw,hp⟩ := htr k g l h hl hh α d hd hd'
  let b := ((-x) % d).toNat
  have hm : 0 < d*q := Nat.mul_pos hd hq
  have hr := g.rp
  have hm' : ((d*q:ℕ):ℝ) ≤ (rack N)^501 := by
    rw [Nat.cast_mul,show (501:ℕ) = 500+1 by decide,pow_succ']
    exact mul_le_mul hd' hq' (by positivity) hr.le
  have hmn : d*q ≤ N := by exact_mod_cast hm'.trans (g.budget (by decide))
  let J := (range (d*q)).filter (fun t => t % d = b % d)
  have hcost : (∑ t ∈ J, |deltaM N (d*q) t|) ≤ 1/((d:ℝ)*(level N)^200) :=
    he g.sq g.price.2 q d b hq hd hmn hs
  have hfold := fold (l:=l) (h:=h) (b:=b) hd hq (fun z => (delta N z:ℂ)) α β a hα
  have hj : J.card = q := hfold.1
  rw [strip_eq hd]
  refine hfold.2.trans ?_
  refine (sum_le_sum (s:=J) (fun t _ => gather (b:=t) g hh hm hm' β Z D hz hD hw (hp t))).trans ?_
  rw [sum_add_distrib,← mul_sum, sum_const, nsmul_eq_mul, hj]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 20*(N:ℝ))) _).trans
    (priceAll g hq hd D hDq)

theorem result : ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, Uniform N ∧ a * root N ≤ cash N ∧
    a * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N := by
  obtain ⟨a,ha,h⟩ := pool
  exact ⟨a,ha,uniform.and h⟩

end Crown

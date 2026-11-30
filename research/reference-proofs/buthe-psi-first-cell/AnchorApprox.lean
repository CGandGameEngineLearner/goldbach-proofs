import MomentBound

open Finset Real
namespace ButheAnchor.Seven

def grid : ℕ := 4096
def unitQ : ℕ := 2^48
def common : ℕ := 144403552893600
def degrees := Finset.range 32

def polyNum (m : ℕ) : ℕ := ∑ j ∈ degrees,
    (common/(j+1)) * (grid-m)^(j+1) * grid^(32-(j+1))
def knot (m : ℕ) := (unitQ*polyNum m)/(common*grid^32)

private theorem divisible : ∀ i : Fin 32, i.val+1 ∣ common := by decide +kernel

private theorem rational_term {u v d e t c j : ℝ}
    (h : u*j=c) (g : d*e=t) (hc : c≠0) (ht : t≠0) (hj : j≠0) (he : e≠0) :
    u*v*d/(c*t) = v/e/j := by
  field_simp
  linear_combination (norm := ring) v*d*e*h + v*c*g

private theorem poly_exact {m : ℕ} (hm : m ≤ grid) :
    (polyNum m:ℝ) / ((common:ℝ)*(grid:ℝ)^32) =
    taylor (((grid-m:ℕ):ℝ)/grid) := by
  unfold polyNum taylor degrees
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have div := divisible ⟨i,hi'⟩
  have mul : ((common/(i+1):ℕ):ℝ)*((i:ℝ)+1)=common := by
    exact_mod_cast Nat.div_mul_cancel div
  have ex : (grid:ℝ)^(32-(i+1))*(grid:ℝ)^(i+1) = (grid:ℝ)^32 := by
    rw [←pow_add, Nat.sub_add_cancel (by omega)]
  push_cast [Nat.cast_sub hm]
  rw [div_pow]
  have gp : (grid:ℝ)≠0 := by norm_num [grid]
  have cp : (common:ℝ)≠0 := by norm_num [common]
  have ip : (i:ℝ)+1≠0 := by positivity
  rw [show 32-(i+1)=31-i by omega] at ex
  exact rational_term mul ex cp (pow_ne_zero _ gp) ip (pow_ne_zero _ gp)

theorem rounded {a b : ℕ} (hb : 0<b) :
    (a/b:ℕ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (a/b:ℕ)+1 := by
  have br : (0:ℝ)<b := by exact_mod_cast hb
  exact ⟨(le_div_iff₀ br).2 (by exact_mod_cast Nat.div_mul_le_self a b),
         (div_le_iff₀ br).2 (by exact_mod_cast (Nat.mul_comm b (a/b+1) ▸ (Nat.lt_mul_div_succ a hb).le))⟩

theorem knot_error {m : ℕ} (lo : 2048 ≤ m) (hi : m≤grid) :
    |Real.log ((m:ℝ)/grid) + (knot m:ℝ)/unitQ| ≤ 1/(2:ℝ)^32+1/unitQ := by
  let x : ℝ := ((grid-m:ℕ):ℝ)/grid
  have g : (grid:ℝ) = 4096 := rfl
  have xr : x=1-(m:ℝ)/grid := by dsimp [x]; rw [Nat.cast_sub hi,g]; ring
  have mr : (2048:ℝ) ≤ m := by exact_mod_cast lo
  have mr' : (m:ℝ) ≤ 4096 := by exact_mod_cast hi
  have hx : 0 ≤ x ∧ x≤1/2 := by rw [xr,g]; constructor <;> linarith
  have hl := Real.abs_log_sub_add_sum_range_le
    (show |x|<1 by rw [abs_of_nonneg hx.1]; linarith [hx.2]) 32
  rw [abs_of_nonneg hx.1] at hl
  have e : x^(32+1)/(1-x) ≤ 1/(2:ℝ)^32 := by
    apply (div_le_iff₀ (by linarith [hx.2])).2
    have p := pow_le_pow_left₀ hx.1 hx.2 33
    norm_num1 at p ⊢; linarith [hx.2]
  have r := rounded (a:=unitQ*polyNum m) (b:=common*grid^32) (by decide)
  change (knot m:ℝ) ≤ _ ∧ _ ≤ (knot m:ℝ)+1 at r
  push_cast at r
  have p := poly_exact hi
  change _ = taylor x at p
  have hh := hl.trans e
  rw [show (1:ℝ)-x=m/grid by linarith [xr]] at hh
  change |taylor x + Real.log ((m:ℝ)/grid)| ≤ _ at hh
  have rr : (unitQ:ℝ)*(polyNum m:ℝ)/((common:ℝ)*(grid:ℝ)^32) = (unitQ:ℝ)*taylor x := by
    rw [←p]; ring
  rw [rr] at r
  have z := abs_le.mp hh
  norm_num [unitQ] at r ⊢
  apply abs_le.mpr
  constructor <;> linarith

def denom (q : ℕ) := 2^(exponent q)
def node (q : ℕ) := (grid*q+denom q-1)/(denom q)
def offset (q : ℕ) := node q*denom q-grid*q
def frac (q : ℕ) := (unitQ*offset q)/(node q*denom q)
def cost (q : ℕ) := knot (node q) + frac q + (frac q)^2/(2*unitQ)

end ButheAnchor.Seven

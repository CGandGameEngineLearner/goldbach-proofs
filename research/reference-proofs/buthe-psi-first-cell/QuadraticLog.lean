import AnchorApprox

open Finset Real
namespace ButheAnchor.Seven

def logTwoQ : ℕ := unitQ*287209/414355
def logQ (q : ℕ) : ℤ := Int.ofNat (exponent q * logTwoQ) - Int.ofNat (cost q)

theorem node_geometry {q : ℕ} (hp : 0<q) :
    2048 ≤ node q ∧ node q ≤ grid ∧
    grid*q ≤ node q*denom q ∧ offset q < denom q := by
  let d := denom q
  have hd : 0<d := by dsimp [d,denom]; positivity
  have h1 : q<d := Nat.lt_log2_self
  have h2 : d ≤ 2*q := by
    dsimp [d,denom,exponent]; rw [pow_succ]; have := Nat.log2_self_le hp.ne'; omega
  have pre : 0<grid*q := Nat.mul_pos (by decide) hp
  have left := Nat.div_mul_le_self (grid*q+d-1) d
  have right := Nat.lt_mul_div_succ (grid*q+d-1) hd
  change node q*d ≤ _ at left
  change _ < d*(node q+1) at right
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (node q)] at right
  have bounds : grid*q ≤ node q*d ∧ node q*d < grid*q+d := by omega
  refine ⟨?_,?_,bounds.1,by change node q*d-grid*q<d; omega⟩
  · by_contra! h
    have hsm := Nat.mul_lt_mul_of_pos_right h hd
    have hgd : 4096*q ≤ node q*d := bounds.1
    omega
  · by_contra! h
    have hbig := Nat.mul_le_mul_right d (show grid+1≤node q by omega)
    rw [Nat.add_mul, Nat.one_mul] at hbig
    have hgd := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0<grid)
    omega

private theorem log_two_window : |Real.log 2-(logTwoQ:ℝ)/unitQ| ≤ 1/10^10+(1:ℝ)/unitQ := by
  have h := abs_le.mp Real.log_two_near_10
  rw [show logTwoQ = 195103586504545 by decide]
  norm_num [unitQ] at h ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem frac_error (q : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2048)
    (h : (frac q:ℝ) ≤ (unitQ:ℝ)*x ∧ (unitQ:ℝ)*x ≤ (frac q:ℝ)+1) :
    |(x+x^2/2)-((frac q:ℝ)+((frac q)^2/(2*unitQ):ℕ))/unitQ| ≤ (3:ℝ)/unitQ := by
  let f : ℝ := (frac q:ℝ)/unitQ
  have fn : 0 ≤ f := by dsimp [f]; positivity
  have hf : f≤x ∧ x≤f+(1:ℝ)/unitQ := by
    dsimp [f]; norm_num [unitQ] at h ⊢; constructor <;> linarith
  have sq := rounded (a:=(frac q)^2) (b:=2*unitQ) (by decide)
  push_cast at sq
  have sqb : (((frac q)^2/(2*unitQ):ℕ):ℝ)/unitQ ≤ f^2/2 ∧
    f^2/2 ≤ (((frac q)^2/(2*unitQ):ℕ):ℝ)/unitQ+(1:ℝ)/unitQ := by
    dsimp [f]; norm_num [unitQ] at sq ⊢; constructor <;> linarith
  have prod := mul_le_mul (show x-f ≤ (1:ℝ)/unitQ by linarith [hf.2])
    (show x+f ≤ 2 by linarith [hf.1]) (by linarith : 0 ≤ x+f) (by positivity)
  have sqle := pow_le_pow_left₀ fn hf.1 2
  rw [add_div]
  change |(x+x^2/2)-(f+_)| ≤ _
  apply abs_le.mpr
  have u : (unitQ:ℝ)=281474976710656 := by norm_num [unitQ]
  rw [u] at prod sqb hf ⊢
  constructor <;> linarith only [prod,sqle,sqb.1,sqb.2,hf.1,hf.2]

theorem logQ_correct {q : ℕ} (hp : 0<q) (hm : q<2^40) :
    |Real.log (q:ℝ)-(logQ q:ℝ)/unitQ| ≤ 1/200000000 := by
  obtain ⟨ml,mu,lo,off⟩ := node_geometry hp
  let m := node q
  let d := denom q
  let x : ℝ := (offset q:ℝ)/((m:ℝ)*d)
  have mn : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < node q)
  have dn : (0:ℝ) < d := by dsimp [d,denom]; positivity
  have mlr : (2048:ℝ)≤ m := by exact_mod_cast ml
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have ox : (offset q:ℝ)<d := by exact_mod_cast off
  have xu : x≤1/2048 := by
    apply (div_le_iff₀ (mul_pos mn dn)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr mlr) dn.le]
  have ofR : (offset q:ℝ)=(m:ℝ)*d-(grid:ℝ)*q := by
    unfold offset; rw [Nat.cast_sub lo]; push_cast; rfl
  have eq : (q:ℝ)=(2:ℝ)^(exponent q)*((m:ℝ)/grid)*(1-x) := by
    have dr : (d:ℝ)=(2:ℝ)^(exponent q) := by simp [d,denom]
    rw [←dr]; dsimp only [x]; rw [ofR]; field_simp [mn.ne',dn.ne',show (grid:ℝ)≠0 by norm_num [grid]]
    <;> ring
  have logeq : Real.log (q:ℝ)=(exponent q:ℝ)*Real.log 2+
      Real.log ((m:ℝ)/grid)+Real.log (1-x) := by
    have mg : 0 < (m:ℝ)/grid := div_pos mn (by norm_num [grid])
    rw [eq,Real.log_mul (mul_pos (by positivity) mg).ne' (by linarith : (1-x)≠0),
      Real.log_mul (by positivity) mg.ne',Real.log_pow]
  have z := Real.abs_log_sub_add_sum_range_le (show |x|<1 by rw [abs_of_nonneg xp]; linarith) 2
  rw [abs_of_nonneg xp] at z
  have er : x^(2+1)/(1-x) ≤ 1/(2:ℝ)^32 := by
    apply (div_le_iff₀ (by linarith)).2
    have := pow_le_pow_left₀ xp xu 3
    norm_num1 at this ⊢; linarith
  have z' := abs_le.mp (z.trans er)
  norm_num [Finset.sum_range_succ] at z'
  have fr := rounded (a:=unitQ*offset q) (b:=node q*denom q) (by exact_mod_cast mul_pos mn dn)
  change (frac q:ℝ) ≤ _ ∧ _ ≤ (frac q:ℝ)+1 at fr
  push_cast at fr
  have fx : (unitQ:ℝ)*offset q/((node q:ℝ)*denom q)=(unitQ:ℝ)*x := by dsimp [x,m,d]; ring
  rw [fx] at fr
  have zz := abs_le.mp (frac_error q xp xu fr)
  have ke := abs_le.mp (knot_error ml mu)
  have e40 : exponent q ≤ 40 := by
    by_contra! h
    have hh : 2^40 ≤ (2:ℕ)^q.log2 := Nat.pow_le_pow_right (by decide) (by unfold exponent at h; omega)
    have := Nat.log2_self_le hp.ne'; omega
  have kk : (exponent q:ℝ) ≤ 40 := by exact_mod_cast e40
  have nn : (0:ℝ) ≤ exponent q := by positivity
  have lt := abs_le.mp log_two_window
  have low := mul_le_mul_of_nonneg_left lt.1 nn
  have high := mul_le_mul_of_nonneg_left lt.2 nn
  rw [logeq]
  have natR (n : ℕ) : ((Int.ofNat n:ℤ):ℝ)=(n:ℝ) := Int.cast_natCast n
  simp only [logQ,cost,Int.cast_sub,natR,Nat.cast_mul,Nat.cast_add]
  dsimp only [m] at *
  apply abs_le.mpr
  have u : (unitQ:ℝ)=281474976710656 := by norm_num [unitQ]
  rw [u] at low high zz ke ⊢
  constructor <;> linarith only [low,high,kk,z'.1,z'.2,zz.1,zz.2,ke.1,ke.2]

end ButheAnchor.Seven

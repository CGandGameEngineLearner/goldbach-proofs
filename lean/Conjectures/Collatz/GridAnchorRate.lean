import Mathlib
import Conjectures.Collatz.GridIntervalCount

open Real Filter
namespace AnchorMesh

/-- A common envelope for the ceiling, the dyadic period and the rate loss. -/
private lemma sizes {z : ℝ} (hz : 1024 ≤ z) {l h : ℕ}
    (el : l = ⌈exp (z^(1/9:ℝ))⌉₊) (eh : h = ⌊z / (2 * log 2)⌋₊) :
    0 < l ∧ 0 < h ∧ (l:ℝ) ≤ exp (z/2) ∧ (2:ℝ)^h ≤ exp (z/2) ∧
    z ≤ 4 * h ∧ 1 + log (2*(l:ℝ)) ≤ 4*z^(1/9:ℝ) := by
  have p : 1 ≤ z := by linarith
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have lu : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hp : 0 < l := by rw [el]; exact Nat.ceil_pos.mpr (exp_pos _)
  have a : (h:ℝ)*log 2 ≤ z/2 := by
    have b : (h:ℝ) ≤ z / (2*log 2) := eh ▸ Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ (by positivity)).mp b]
  have b : z ≤ 4 * (h:ℝ) := by
    have u : z / (2*log 2) < (h:ℝ)+1 := eh ▸ Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by positivity)).mp u,
      mul_le_mul_of_nonneg_left lu (by positivity : 0 ≤ (h:ℝ)+1)]
  have y : 1 ≤ z^(1/9:ℝ) := one_le_rpow p (by norm_num)
  have hl : log (l:ℝ) ≤ log 2 + z^(1/9:ℝ) := by
    have u : (l:ℝ) < exp (z^(1/9:ℝ))+1 := el ▸ Nat.ceil_lt_add_one (by positivity)
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add,exp_log (by norm_num)]
    linarith [Real.add_one_le_exp (z^(1/9:ℝ))]
  refine ⟨hp,?_,?_,?_,b,?_⟩
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero] at b
    linarith
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    have r : z^(1/9:ℝ) ≤ √z := by
      rw [sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le p (by norm_num)
    have q : √z ≤ z/4 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith⟩
    linarith
  · simpa only [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] using exp_le_exp.mpr a
  · rw [Real.log_mul (by norm_num) (by positivity)]
    linarith

/-- Rounding to a multiple removes less than one full block. -/
private lemma packing {z : ℝ} (hz : 1024 ≤ z) {X l k : ℕ}
    (ex : (X:ℝ) = exp z) (pl : 0 < l) (el : (l:ℝ) ≤ exp (z/2))
    (ek : k = ⌊(2*(X:ℝ)) / z^(1/10:ℝ)⌋₊ / l) :
    0 < k ∧ k*l ≤ X ∧ z * exp (z/2) ≤ (k:ℝ)*l := by
  have p : 1 ≤ z := by linarith
  have px : 0 < (X:ℝ) := ex.symm ▸ exp_pos _
  have y : 2 ≤ z^(1/10:ℝ) := by
    have e := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2^(10:ℕ))
      (show (2:ℝ)^(10:ℕ) ≤ z by norm_num; exact hz) (by norm_num : (0:ℝ) ≤ 1/10)
    rwa [← Real.rpow_natCast_mul (by norm_num), show (↑(10:ℕ):ℝ)*(1/10) = 1 by norm_num,
      Real.rpow_one] at e
  have u : z^(1/10:ℝ) ≤ z := Real.rpow_le_self_of_one_le p (by norm_num)
  have grow : z^2 ≤ exp (z/2) := by
    have a := Real.pow_div_factorial_le_exp (z/2) (by positivity) 3
    norm_num [Nat.factorial] at a
    nlinarith only [a,mul_le_mul_of_nonneg_right hz (sq_nonneg z)]
  have ge : z * exp (z/2) ≤ (X:ℝ) / z^(1/10:ℝ) := by
    rw [le_div_iff₀ (by positivity),ex]
    calc
      _ ≤ z*exp (z/2)*z := mul_le_mul_of_nonneg_left u (by positivity)
      _ = exp (z/2)*z^2 := by ring
      _ ≤ exp (z/2)*exp (z/2) := mul_le_mul_of_nonneg_left grow (by positivity)
      _ = exp z := by rw [← exp_add,add_halves]
  let N := ⌊(2*(X:ℝ)) / z^(1/10:ℝ)⌋₊
  have hi : k*l ≤ N := ek ▸ Nat.div_mul_le_self _ _
  have lo : N < k*l+l := by
    rw [ek]
    change N < N / l * l + l
    have a := Nat.mod_add_div N l
    rw [mul_comm l] at a
    have r := Nat.mod_lt N pl
    omega
  have d : (2*(X:ℝ)) / z^(1/10:ℝ) < (k:ℝ)*l+l :=
    (Nat.lt_floor_add_one _).trans_le (by
      change (N:ℝ)+1 ≤ (k:ℝ)*l+l
      exact_mod_cast Nat.succ_le_of_lt lo)
  have b : z*exp (z/2) ≤ (k:ℝ)*l := by
    rw [mul_div_assoc] at d
    linarith [le_mul_of_one_le_left (exp_pos (z/2)).le p]
  refine ⟨?_,hi.trans ?_,b⟩
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at b
    exact (not_lt_of_ge b) (by positivity)
  · have bound : (N:ℝ) ≤ X := (Nat.floor_le (by positivity)).trans
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    exact_mod_cast bound

/-- The exponents match exactly, including the logarithm of the ceiling. -/
private lemma trade {z : ℝ} {h l : ℕ} (p : 1 ≤ z) (ph : 0 < h) (pl : 0 < l)
    (height : z ≤ 4*h) (width : 1+log (2*(l:ℝ)) ≤ 4*z^(1/9:ℝ)) :
    (1+log ((2*l:ℕ):ℝ))^4 * z^(1/18:ℝ) ≤ 512*√(h:ℝ) := by
  push_cast
  have pos : 0 ≤ 1+log (2*(l:ℝ)) := by
    apply add_nonneg zero_le_one
    apply log_nonneg
    have t : 1 ≤ (l:ℝ) := by exact_mod_cast pl
    linarith
  calc
    _ ≤ (4*z^(1/9:ℝ))^4 * z^(1/18:ℝ) := by gcongr
    _ = 256*√z := by
      rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast (by linarith : 0 ≤ z),
        ← Real.rpow_add (by linarith : 0 < z),Real.sqrt_eq_rpow]
      norm_num
    _ ≤ 512*√(h:ℝ) := by
      have v : √z ≤ 2*√(h:ℝ) := by
        apply Real.sqrt_le_iff.mpr
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        exact ⟨by positivity,by linarith⟩
      linarith

private lemma anchor_bound {z C : ℝ} {h k l B V : ℕ} (p : 1 ≤ z) (ph : 0 < h)
    (c : 0 < C) (cost : (B:ℝ)*√(h:ℝ) ≤ C*2^h * (1+log ((2*l:ℕ):ℝ))^4)
    (price : (1+log ((2*l:ℕ):ℝ))^4 * z^(1/18:ℝ) ≤ 512*√(h:ℝ))
    (size : (l:ℝ)*z ≤ (k:ℝ)*l) (period : (2:ℝ)^h ≤ (k:ℝ)*l)
    (bad : V ≤ ((k-1)*l/2^h+1)*B) :
    ((l:ℝ)+V)*z^(1/18:ℝ) ≤ (1+1024*C)*(k:ℝ)*l := by
  have b : (B:ℝ)*z^(1/18:ℝ) ≤ C*2^h*512 := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<h))
    rw [mul_right_comm (B:ℝ), mul_assoc (C * 2^h)]
    apply le_trans (mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ z^(1/18:ℝ)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left price (by positivity)
  let d := (k-1)*l/2^h
  have bound : (d:ℝ)*2^h ≤ (k:ℝ)*l := by
    exact_mod_cast (Nat.div_mul_le_self ((k-1)*l) (2^h)).trans
      (Nat.mul_le_mul_right l (Nat.sub_le k 1))
  have u : (V:ℝ) ≤ ((d:ℝ)+1)*B := by exact_mod_cast bad
  have vb : (V:ℝ)*z^(1/18:ℝ) ≤ 1024*C*((k:ℝ)*l) := by
    apply le_trans (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ z^(1/18:ℝ)))
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (d:ℝ)+1))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add bound period) c.le]
  have a := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le p
    (by norm_num : (1:ℝ)/18 ≤ 1)) (Nat.cast_nonneg (α := ℝ) l)
  linarith only [a.trans size,vb]
end AnchorMesh


theorem Conjectures.Collatz.GridAnchorRate : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h n => ∑ i ∈ Finset.range h, (Tn i n % 2); let E : ℕ → ℕ → ℕ → Prop := fun h l n => ∀ i : ℕ, i < l → Tn h (n + i) = Tn h n; let S : ℕ → ℕ → ℕ → Prop := fun h l n => E h l n ∧ ∀ i : ℕ, i < l → q h (n + i) = q h n; let B : ℕ → ℕ → ℕ := fun h l => cnt (2 ^ h) (fun n => ¬ S h l n); let W : ℕ → ℕ → ℕ → ℕ → ℕ := fun h l a m => cnt m (fun j => ¬ E h l (a + j)); let L : ℕ → ℕ := fun X => Nat.ceil (Real.exp (Real.rpow (Real.log X) (1 / 9))); let K : ℕ → ℕ := fun X => Nat.floor ((2 * (X : ℝ)) / Real.rpow (Real.log X) (1 / 10)) / L X; let H : ℕ → ℕ := fun X => Nat.floor (Real.log X / (2 * Real.log 2)); (∃ C : ℝ, 0 < C ∧ ∀ h l : ℕ, 0 < h → 0 < l → (B h l : ℝ) * Real.sqrt h ≤ C * (2 : ℝ) ^ h * (1 + Real.log l) ^ 4) → ∃ D : ℝ, 0 < D ∧ ∀ t : ℕ, 0 < t → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < L X ∧ 0 < K X ∧ K X * L X ≤ X ∧ t * 2 ^ H X ≤ X ∧ ((L X : ℝ) + W (H X) (2 * L X) (X + 1) ((K X - 1) * L X)) * Real.rpow (Real.log X) (1 / 18) ≤ D * (K X : ℝ) * L X)) := by
  classical
  intro T Tn cnt q E S B W L K H
  rintro ⟨C,c,cost⟩
  refine ⟨1+1024*C,by positivity,?_⟩
  intro t _
  have gl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop (0:ℕ),gl.eventually (eventually_ge_atTop 1024),
    gl.eventually (eventually_ge_atTop (t:ℝ))] with X xp hz ht
  let z := Real.log X
  change 1024 ≤ z at hz
  change (t:ℝ) ≤ z at ht
  have p : 1 ≤ z := by linarith
  have ex : (X:ℝ) = exp z := (Real.exp_log (by positivity)).symm
  obtain ⟨pl,ph,small,period,height,width⟩ :=
    AnchorMesh.sizes (l := L X) (h := H X) hz rfl rfl
  obtain ⟨pk,b,ge⟩ := AnchorMesh.packing (k := K X) hz ex pl small rfl
  have safe : (t:ℝ)*2^(H X) ≤ X :=
    (mul_le_mul ht period (by positivity) (by linarith)).trans
      (ge.trans (by exact_mod_cast b))
  refine ⟨xp,pl,pk,b,by exact_mod_cast safe,?_⟩
  apply AnchorMesh.anchor_bound p ph c (cost (H X) (2*L X) ph (by omega))
    (AnchorMesh.trade p ph pl height width)
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ z)).trans ge
  · exact period.trans ((le_mul_of_one_le_left (exp_pos _).le p).trans ge)
  · exact (Conjectures.Collatz.GridIntervalCount (H X) (2*L X) (X+1) ((K X - 1)*L X)).2

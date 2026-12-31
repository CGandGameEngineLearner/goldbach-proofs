import Mathlib

-- Main and error factor bounds adapted from kamyururi's TriangleLogSaving.Gp03.
namespace SignedGF
open Filter
private lemma mainFactor (B A u : ℝ) (k e : ℕ)
    (hb : 0 < B) (ha : 0 ≤ A) (hba : 4 * B * A ≤ 1)
    (hk : 16 ≤ (k:ℝ)) (hu : 8*u ≤ k)
    (he : (e:ℝ) ≤ u) (hel : (e:ℝ)*Real.log B ≤ u) :
    B^k * A^(k-e) * Real.exp u ≤ 1/8 := by
  have ek : e ≤ k := by exact_mod_cast (show (e:ℝ) ≤ k by linarith)
  have hsmall : B * A ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_three] :
      Real.exp 1 ≤ 4) (mul_nonneg hb.le ha)).trans (by linarith)
  calc
    _ = B^e * (B*A)^(k-e) * Real.exp u := by
      rw [mul_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le ek]
    _ ≤ B^e * (Real.exp (-1))^(k-e) * Real.exp u := by
      gcongr
    _ = Real.exp ((e:ℝ)*Real.log B + ((k-e:ℕ):ℝ)*(-1) + u) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hb]
    _ ≤ Real.exp (-8) := by
      rw [Real.exp_le_exp,Nat.cast_sub ek]
      linarith
    _ ≤ _ := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 8])

private lemma errFactor (B u : ℝ) (n k : ℕ) (hn : (0:ℝ) < n)
    (hb : 0 < B) (hs : (k:ℝ)*Real.log B + u + 1 ≤ Real.log n/2) :
    2 * (B^k * Real.exp u) ≤ Real.sqrt n := by
  calc
    _ ≤ Real.exp 1 * (B^k * Real.exp u) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity)
    _ = Real.exp ((k:ℝ)*Real.log B + u + 1) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hb,mul_comm]
    _ ≤ Real.exp (Real.log n/2) := Real.exp_le_exp.mpr hs
    _ = _ := by rw [Real.exp_half,Real.exp_log hn]

private lemma combine (n k e y : ℕ) (A u : ℝ) (hn : (0:ℝ) < n)
    (hy : 2 ≤ y) (hyE : (y:ℝ)^(16*k) ≤ Real.sqrt n)
    (ha : 0 ≤ A) (hba : 4 * (16*(k:ℝ)) * A ≤ 1)
    (hk : 16 ≤ (k:ℝ)) (hu : 8*u ≤ k)
    (he : (e:ℝ) ≤ u) (hel : (e:ℝ)*Real.log (16*k) ≤ u)
    (hs : (k:ℝ)*Real.log (16*k) + u + 1 ≤ Real.log n/2) :
    (2:ℝ)^(3*k)*(k:ℝ)^k*2^k *
      (4*n*A^(k-e)+(y:ℝ)^(16*(k-e))) * Real.exp u ≤ n := by
  let B := 16*(k:ℝ)
  have hb : 0 < B := by unfold B; linarith
  have eq : (2:ℝ)^(3*k)*(k:ℝ)^k*2^k = B^k := by
    rw [pow_mul,← mul_pow,← mul_pow]
    unfold B
    congr 1
    ring
  have m := mainFactor B A u k e hb ha hba hk hu he hel
  have z := errFactor B u n k hn hb hs
  have small : (y:ℝ)^(16*(k-e)) ≤ Real.sqrt n :=
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ y by omega) : (1:ℝ) ≤ y)
      (by omega : 16*(k-e) ≤ 16*k)).trans hyE
  have em : B^k * Real.exp u * (y:ℝ)^(16*(k-e)) ≤ (n:ℝ)/2 := by
    have h := mul_le_mul z small (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hn.le] at h
    linarith only [h]
  rw [eq]
  linarith only [em,mul_le_mul_of_nonneg_left m hn.le]


lemma estimate (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n →
    let L := Real.log n
    let H := Real.sqrt (Real.sqrt L)
    0 < Real.log L ∧ ∃ k e y : ℕ, e < k ∧ 2*(k:ℝ) ≤ Real.sqrt L ∧
    2 ≤ y ∧ 2*y < n ∧ Real.log y ≤ Real.sqrt L ∧ (∀ b : ℕ, (b:ℝ) * Real.log L ≤ c*H → b ≤ e) ∧
    (2:ℝ)^(3*k)*(k:ℝ)^k*2^k *
      (4*n*(C*Real.log L/Real.log ((y:ℝ)+1))^(k-e) +
       (y:ℝ)^(16*(k-e))) * Real.exp (c*H) ≤ n := by
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have limH := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp lim)
  have limLog := Real.tendsto_log_atTop.comp lim
  let T := 256*(C+1)
  have hT : 0 < T := by unfold T; positivity
  have sm := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1/T)
  refine ⟨1/16, by norm_num, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [limH.eventually_ge_atTop 128,lim.eventually_ge_atTop 1,
      limLog.eventually_ge_atTop 1, limH.eventually sm] with n hh hL hU hsm
  intro hn L H
  change 128 ≤ H at hh
  change 1 ≤ L at hL
  change 1 ≤ Real.log L at hU
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < H := by linarith
  have h2 : H^2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
  have h4 : H^4 = L := by rw [show 4=2*2 by decide,pow_mul,h2,Real.sq_sqrt (by linarith : 0 ≤ L)]
  have hlog : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hlog' : Real.log L = 4 * Real.log H := by
    calc
      _ = Real.log (H^4) := congrArg Real.log h4.symm
      _ = _ := by rw [Real.log_pow]; norm_num
  have hsmall : Real.log H ≤ 1/T * H := by
    change ‖Real.log H‖ ≤ 1/T * ‖H‖ at hsm
    simpa only [Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg hlog] using hsm
  rw [one_div, inv_mul_eq_div,le_div_iff₀ hT] at hsmall
  unfold T at hsmall
  have hl1 : Real.log L ≤ H := by nlinarith [mul_nonneg hC.le hlog]
  have hl2 : 64*C*Real.log L ≤ H := by rw [hlog']; linarith
  have hs : 128 * H ≤ Real.sqrt L := by rw [← h2]; nlinarith
  have hs0 : 128 ≤ Real.sqrt L := by linarith
  have hs1 : (Real.sqrt L)^2 = L := Real.sq_sqrt (by linarith)
  have hs2 : 128 * Real.sqrt L ≤ L := by nlinarith
  let k := ⌊H⌋₊
  let u := 1/16*H
  let e := ⌊u / Real.log L⌋₊
  let y := ⌊Real.exp (Real.sqrt L)⌋₊
  have kl : (k:ℝ) ≤ H := Nat.floor_le hp.le
  have kr : H < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 16 ≤ (k:ℝ) := by linarith
  have hu : 8*u ≤ k := by unfold u; linarith
  have upos : 0 < Real.log L := by linarith
  have ue : 0 ≤ u := by unfold u; positivity
  have eu : (e:ℝ) * Real.log L ≤ u :=
    (le_div_iff₀ upos).mp (Nat.floor_le (div_nonneg ue upos.le))
  have ele : (e:ℝ) ≤ u := (le_mul_of_one_le_right (Nat.cast_nonneg _) hU).trans eu
  have ek : e < k := by exact_mod_cast (show (e:ℝ) < k by linarith only [ele,hu,hk])
  have hy : 2 ≤ y := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (Real.sqrt L)])
  have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hyl : Real.log y ≤ Real.sqrt L :=
    (Real.log_le_iff_le_exp hy0).mpr (Nat.floor_le (Real.exp_pos _).le)
  have hyl' : Real.sqrt L ≤ Real.log ((y:ℝ)+1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  have hyn : 2*y < n := by
    suffices h : 2*(y:ℝ) < n by exact_mod_cast h
    rw [← Real.log_lt_log_iff (by positivity) hn0,Real.log_mul (by norm_num) hy0.ne']
    change Real.log 2 + Real.log y < L
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hyerr : (y:ℝ)^(16*k) ≤ Real.sqrt n := by
    have he : Real.exp (Real.log n/2) = Real.sqrt n := by rw [Real.exp_half,Real.exp_log hn0]
    rw [← he]
    rw [← Real.exp_log (pow_pos hy0 (16*k)),Real.exp_le_exp,Real.log_pow]
    push_cast
    change 16*(k:ℝ) * Real.log y ≤ L/2
    nlinarith only [mul_le_mul_of_nonneg_left hyl (show 0 ≤ (k:ℝ) by positivity),
      mul_le_mul_of_nonneg_right (show 32*(k:ℝ) ≤ Real.sqrt L by linarith) (Real.sqrt_nonneg L),hs1]
  refine ⟨upos,k,e,y,ek,by linarith,hy,hyn,hyl,?_,?_⟩
  · intro b hb
    exact Nat.le_floor ((le_div_iff₀ upos).mpr hb)
  have yp : 0 < Real.log ((y:ℝ)+1) := by linarith
  have logb : Real.log (16*(k:ℝ)) ≤ Real.log L := Real.log_le_log (by positivity) (by linarith)
  refine combine n k e y _ u hn0 hy hyerr
    (div_nonneg (mul_nonneg hC.le upos.le) yp.le) ?_ hk hu ele
    ((mul_le_mul_of_nonneg_left logb (Nat.cast_nonneg e)).trans eu) ?_
  · rw [← mul_div_assoc,div_le_iff₀ yp,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (k:ℝ) by positivity),
      mul_le_mul_of_nonneg_right kl hp.le,h2,hyl']
  · change _ ≤ L/2
    linarith only [mul_le_mul_of_nonneg_left (logb.trans hl1) (show 0 ≤ (k:ℝ) by positivity),
      mul_le_mul_of_nonneg_right kl hp.le,h2,hs2,hs0,hs,kl,hu]
end SignedGF

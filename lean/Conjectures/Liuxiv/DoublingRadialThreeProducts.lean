import Mathlib
-- Jihao Liu, liuxiv:2612.0205v2 §5, Construction 5.6(1)–(2), p. 43 and §7, Set-up 7.1(6), p. 65 · G. Gasper and M. Rahman, Basic Hypergeometric Series, 2nd ed., §1.2 (q-shifted factorials)

open Filter Topology

theorem drconst {Q : ℂ} (hQ : 1 < ‖Q‖) (f : ℂ → ℂ) (hf : Continuous f)
    (h : ∀ z, f (z/Q) = f z) (z : ℂ) : f z = f 1 := by
  have hq : ‖Q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hQ
  have hlim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have ha (w : ℂ) : f w = f 0 := by
    have hx (n : ℕ) : f (w * (Q⁻¹)^n) = f w := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv, h, ih]
    have hl : Tendsto (fun n : ℕ => w * (Q⁻¹)^n) atTop (𝓝 0) := by
      simpa using hlim.const_mul w
    have hh : Tendsto (fun n : ℕ => f (w * (Q⁻¹)^n)) atTop (𝓝 (f 0)) :=
      (hf.tendsto 0).comp hl
    simp only [hx] at hh
    exact tendsto_nhds_unique tendsto_const_nhds hh
  exact (ha z).trans (ha 1).symm

theorem drN {Q r : ℂ} {e : ℕ} {N : ℕ → ℂ} (h0 : N 0 = 0)
    (h : ∀ m, N (m+1) = Q*N m + (Q-1)*(r*Q^(e+2*m)+1)) (m : ℕ) :
    N (m+1) = (Q^(m+1)-1)*(r*Q^(e+m)+1) := by
  induction m with
  | zero => rw [h, h0]; simp
  | succ m ih =>
    rw [h, ih]
    simp only [two_mul, pow_add, pow_one]
    ring


theorem drcoef (q s : ℂ) (U : Bool) (e : ℕ) (N : ℕ → ℂ) (hq : 1 < ‖q‖)
    (hs : s^2=q) :
    let Q := if U then q^2 else q
    let r := if U then q else 1
    let c := fun m : ℕ => (if U then q^(e+1) else s^e) * Q^m
    let a := fun m : ℕ => c m * N (m+1) / (r * Q^(e+2*m+1))
    N 0 = 0 →
    (∀ m, N (m+1) = Q*N m + (Q-1)*(r*Q^(e+2*m)+1)) →
    1 < ‖Q‖ ∧ (∀ m, c m ≠ 0) ∧ (∀ m, c (m+1) = c m * Q) ∧
    a 0 = (1-1/Q)*(c 0+r/c 0) ∧
    ∀ m, a (m+1)=a m+(1-1/Q)*(c (m+1)+r/c (m+1)) := by
  intro Q r c a h0 h
  have hq0 : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ : 1 < ‖Q‖ := by
    cases U
    · exact hq
    · change 1 < ‖q^2‖
      rw [norm_pow]
      nlinarith
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : r ≠ 0 := by unfold r; split <;> simp [hq0]
  have hsq : c 0 ^ 2 = r ^ 2 * Q ^ e := by
    cases U
    · simp only [c, r, Q, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, one_pow, one_mul]
      rw [← pow_mul, mul_comm e, pow_mul, hs]
    · simp only [c, r, Q, ↓reduceIte, pow_zero, mul_one]
      rw [pow_succ q e, mul_pow, ← pow_mul, mul_comm e, pow_mul, mul_comm]
  have hc : c 0 ≠ 0 := by
    intro hz
    have hn : r^2 * Q^e ≠ 0 := by positivity
    apply hn
    rw [← hsq, hz, zero_pow (by decide : 2 ≠ 0)]
  have hform (m : ℕ) : c m = c 0 * Q^m := by simp [c]
  have hne (m : ℕ) : c m ≠ 0 := by rw [hform]; positivity
  have hrec (m : ℕ) : c (m+1) = c m * Q := by unfold c; rw [pow_succ Q m, mul_assoc]
  have haf (m : ℕ) : a m = (c m + r/c 0)*(1-1/Q^(m+1)) := by
    unfold a
    rw [drN h0 h m, hform m]
    simp only [two_mul, pow_add, pow_one]
    field_simp
    ring_nf
    rw [hsq]
    ring
  refine ⟨hQ, hne, hrec, ?_, ?_⟩
  · rw [haf, pow_one, mul_comm]
  · intro m
    rw [haf (m+1), haf m, hrec, hform m, pow_succ Q (m+1), pow_succ Q m]
    field_simp
    ring


theorem drprod (q s t : ℂ) (U : Bool) (e : ℕ) (hq : q ≠ 0) (hs : s^2 = q) (he : e ≤ 1) :
    let Q := if U then q^2 else q
    let r := if U then q else 1
    let c := fun m : ℕ => (if U then q^(e+1) else s^e) * Q^m
    let T := fun m : ℕ =>
      let d := e + 2*m
      if U then ∏ j ∈ Finset.range d, (1 + (-1 : ℂ)^(d+j) * (t/q^j))
      else ∏ j ∈ Finset.range m, (1 - t^2/q^(2*j+e))
    T 0 = (if U then (1-t)^e else 1) ∧
      ∀ m, T (m+1) = (1+r*(t/c m))*(1-t/c m)*T m := by
  cases U <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor
    · simp
    intro m
    have hc : (s^e * q^m)^2 = q^(2*m+e) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm e, pow_mul, hs,
        ← pow_mul, Nat.mul_comm m, mul_comm, ← pow_add]
    rw [Finset.prod_range_succ, ← hc, ← div_pow]
    ring
  · constructor
    · interval_cases e <;> simp [sub_eq_add_neg]
    intro m
    let d := e + 2*m
    have hc : q^(e+1) * (q^2)^m = q^(d+1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have ha : q * (t/q^(d+1)) = t/q^d := by
      rw [pow_succ]
      field_simp
    have hsign (j : ℕ) : (-1 : ℂ)^(d+2+j) = (-1 : ℂ)^(d+j) := by
      rw [show d+2+j = d+j+2 by omega, pow_add]
      ring
    have hp : (-1 : ℂ)^(d+d) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    have hn : (-1 : ℂ)^(d+(d+1)) = -1 := by
      rw [← add_assoc, pow_succ, hp, one_mul]
    rw [hc, ha, show e + 2*(m+1) = d + 2 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ]
    simp only [hsign, hp, hn]
    ring


theorem driter (Q r t : ℂ) (c a : ℕ → ℂ) (P : ℕ → ℂ → ℂ) (T : ℕ → ℂ)
    (hc : ∀ m, c m ≠ 0) (hs : ∀ m, c (m+1)=c m*Q) (hq : 1 < ‖Q‖)
    (hp : ∀ m, Continuous (P m)) (h0 : ∀ z, P 0 z=T 0)
    (hf : ∀ m z, P (m+1) (z/Q) = P (m+1) z + t*z*a m*P m z)
    (hv : ∀ m, P (m+1) 1 = (1-t*c m)*(1-t/c m)*P m 1)
    (hT : ∀ m, T (m+1) = (1+r*(t/c m))*(1-t/c m)*T m)
    (h : ∀ m z, z*P (m+1) z = (1-t*c m*z)*(z-t/c m)*P m z +
      (1-z)*(1+r*z)*(t/c m)*P m (Q*z)) :
    ∀ m, P (m+1) (t/c m) = T (m+1) := by
  by_cases ht : t = 0
  · subst t
    have h1 (m : ℕ) : P m 1 = T m := by
      induction m with
      | zero => exact h0 1
      | succ m ih => rw [hv, hT, ih]; simp
    intro m
    exact (drconst hq (P (m+1)) (hp (m+1)) (fun z => by simpa using hf m z)
      (0 / c m)).trans (h1 (m+1))
  have hQ : Q ≠ 0 := by
    intro he
    norm_num [he] at hq
  have step (m : ℕ) (hi : P m (Q*(t/c m)) = T m) :
      P (m+1) (t/c m) = T (m+1) := by
    apply mul_left_cancel₀ (div_ne_zero ht (hc m))
    rw [h, hi, hT, sub_self, mul_zero, zero_mul, zero_add]
    ring
  intro m
  induction m with
  | zero => exact step 0 (h0 _)
  | succ m ih =>
    apply step
    have harg : Q * (t / c (m+1)) = t / c m := by
      rw [hs]
      field_simp
    rw [harg, ih]


theorem drscalar {Q c r : ℂ} (hQ : Q ≠ 0) (hc : c ≠ 0) (t z : ℂ) :
    let H := fun z : ℂ => 1+t^2+(r-1)*t/c-t*(c+r/c)*z
    let B := fun z : ℂ => (1-z)*(1+r*z)*(t/c)
    (H (z/Q) - H z = t*z*((1-1/Q)*(c+r/c))) ∧
    (z*H (z/Q)-Q*B (z/Q) = (1-t*(c/Q)*z)*(z-t/(c/Q))) ∧
    (Q*B z = (1-z)*(1+r*z)*(t/(c/Q))) ∧
    (z*H z - B z = (1-t*c*z)*(z-t/c)) ∧
    (H 1 = (1-t*c)*(1-t/c)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring


theorem drstep {Q r c t a b : ℂ} {F P G : ℂ → ℂ}
    (hQ : 1 < ‖Q‖) (hc : c ≠ 0) (ha : a = b+(1-1/Q)*(c+r/c))
    (hF : Continuous F) (hP : Continuous P) (hG : Continuous G)
    (hp : ∀ z, P (z/Q) = P z + t*z*b*F z)
    (hg : ∀ z, G (z/Q) = G z + t*z*a*P z)
    (hv : G 1 = (1-t*c)*(1-t/c)*P 1)
    (hip : ∀ z, b*(z*P z) = b*((1-t*(c/Q)*z)*(z-t/(c/Q))*F z +
        (1-z)*(1+r*z)*(t/(c/Q))*F (Q*z))) (z : ℂ) :
    z*G z = (1-t*c*z)*(z-t/c)*P z + (1-z)*(1+r*z)*(t/c)*P (Q*z) := by
  have hn : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
  let H := fun z : ℂ => 1+t^2+(r-1)*t/c-t*(c+r/c)*z
  let B := fun z : ℂ => (1-z)*(1+r*z)*(t/c)
  let D := fun x : ℂ => G x - H x * P x + Q*t*B x*b*F (Q*x)
  have hH : Continuous H := continuous_const.sub (continuous_const.mul continuous_id)
  have hB : Continuous B := ((continuous_const.sub continuous_id).mul
    (continuous_const.add (continuous_const.mul continuous_id))).mul continuous_const
  have hd : Continuous D := (hG.sub (hH.mul hP)).add
    (((continuous_const.mul hB).mul continuous_const).mul
      (hF.comp (continuous_const.mul continuous_id)))
  have hs (x : ℂ) : D (x/Q) = D x := by
    obtain ⟨h1,h2,h3,_,_⟩ := drscalar (r := r) hn hc t x
    have ih : b*(x*P x) = b*((x*H (x/Q)-Q*B (x/Q))*F x + Q*B x*F (Q*x)) := by
      rw [show x*H (x/Q)-Q*B (x/Q) = _ from h2, show Q*B x = _ from h3]
      exact hip x
    change H (x/Q) - H x = _ at h1
    unfold D
    rw [hg, hp, mul_div_cancel₀ _ hn, ha]
    linear_combination t * ih - P x * h1
  obtain ⟨_,_,_,h4,h5⟩ := drscalar (r := r) hn hc t z
  have hv' : H 1 = (1-t*c)*(1-t/c) := h5
  have hD : D z = 0 := by
    rw [drconst hQ D hd hs z]
    unfold D
    rw [hv', hv]
    simp [B]
  have hz := hp (Q*z)
  rw [mul_div_cancel_left₀ _ hn] at hz
  unfold D at hD
  change z*H z - B z = _ at h4
  rw [← h4]
  change z*G z = (z*H z-B z)*P z+B z*P (Q*z)
  linear_combination z*hD+B z*hz



theorem Conjectures.Liuxiv.DoublingRadialThreeProducts : (∀ (q s t : ℂ) (U : Bool) (e : ℕ) (N : ℕ → ℂ) (P : ℕ → ℂ → ℂ),
  1 < ‖q‖ → s^2 = q → e ≤ 1 →
  let Q := if U then q^2 else q
  let r := if U then q else 1
  let c := fun m : ℕ => (if U then q^(e+1) else s^e) * Q^m
  let a := fun m : ℕ => c m * N (m+1) / (r * Q^(e+2*m+1))
  N 0 = 0 →
  (∀ m, N (m+1) = Q*N m + (Q-1)*(r*Q^(e+2*m)+1)) →
  (∀ m, Continuous (P m)) →
  (∀ z, P 0 z = if U then (1-t)^e else 1) →
  (∀ m z, P (m+1) (z/Q) = P (m+1) z + t*z*a m*P m z) →
  (∀ m, P (m+1) 1 = (1-t*c m)*(1-t/c m)*P m 1) →
  ∀ m : ℕ,
    let d := e + 2*(m+1)
    P (m+1) (t/c m) =
      if U then ∏ j ∈ Finset.range d, (1 + (-1 : ℂ)^(d+j) * (t/q^j))
      else ∏ j ∈ Finset.range (m+1), (1 - t^2/q^(2*j+e))) := by
  intro q s t U e N P hq hs he Q r c a hN hrec hp h0 hf hv
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  obtain ⟨hQ,hc,hc',ha0,ha⟩ := drcoef q s U e N hq hs hN hrec
  have hn : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
  obtain ⟨hT0,hT⟩ := drprod q s t U e hq0 hs he
  let T := fun m : ℕ =>
    let d := e + 2*m
    if U then ∏ j ∈ Finset.range d, (1 + (-1 : ℂ)^(d+j) * (t/q^j))
    else ∏ j ∈ Finset.range m, (1 - t^2/q^(2*j+e))
  apply driter Q r t c a P T hc hc' hQ hp (fun z => (h0 z).trans hT0.symm) hf hv hT
  intro m
  induction m with
  | zero =>
    exact drstep (b := 0) (F := P 0) hQ (hc 0) (by rw [zero_add]; exact ha0)
      (hp 0) (hp 0) (hp 1) (fun z => by simp [h0]) (hf 0) (hv 0) (fun z => by simp)
  | succ m ih =>
    apply drstep hQ (hc (m+1)) (ha m) (hp m) (hp (m+1)) (hp (m+2)) (hf m) (hf (m+1)) (hv (m+1))
    intro z
    have hdiv : c (m+1)/Q = c m := by rw [show c (m+1) = c m * Q from hc' m, mul_div_cancel_right₀ _ hn]
    change a m * (z * P (m+1) z) = a m * ((1-t*(c (m+1)/Q)*z)*(z-t/(c (m+1)/Q))*P m z +
      (1-z)*(1+r*z)*(t/(c (m+1)/Q))*P m (Q*z))
    rw [hdiv, ih]

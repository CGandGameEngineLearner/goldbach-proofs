import Mathlib

namespace ChiBasis

open scoped Classical

noncomputable section

def sign (s : Bool) : ℤ := if s then -1 else 1

def c4 (e : Bool) (q : ℕ) : ℤ := if e ∧ q % 4 = 3 then -1 else 1

def c8 (e : Bool) (q : ℕ) : ℤ := if e ∧ (q % 8 = 3 ∨ q % 8 = 5) then -1 else 1

def target (s : Bool) (r : Fin 4) : ℕ := if s then 7 - 2 * r.val else 2 * r.val + 1

/-- The two sign characters distinguish the four odd residues modulo eight. -/
lemma residue (s : Bool) (r : Fin 4) (u : Fin 8) (hu : u.val % 2 = 1) :
    (∑ e : Bool, c4 e (target s r) * c4 e u.val) *
      (∑ e : Bool, c8 e (target s r) * c8 e u.val) =
      if ((sign s * (u.val : ℤ) : ℤ) : ZMod 8) = ((2*r.val+1 : ℕ) : ZMod 8)
      then (4 : ℤ) else 0 := by
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have odd : u.val = 1 ∨ u.val = 3 ∨ u.val = 5 ∨ u.val = 7 := by omega
  rcases odd with e | e | e | e <;> rw [e] <;> cases s <;> fin_cases r <;> decide

lemma eight (s : Bool) (r : Fin 4) (q : ℕ) (hq : q % 2 = 1) :
    (∑ e : Bool, c4 e (target s r) * c4 e q) *
      (∑ e : Bool, c8 e (target s r) * c8 e q) =
      if ((sign s * (q : ℤ) : ℤ) : ZMod 8) = ((2*r.val+1 : ℕ) : ZMod 8)
      then (4 : ℤ) else 0 := by
  have t := residue s r ⟨q % 8, by omega⟩ (by change q % 8 % 2 = 1; omega)
  simpa only [c4, c8, show q % 8 % 4 = q % 4 by omega, Nat.mod_mod, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_mod] using t

def symbol (p : ℕ) (hp : Nat.Prime p) (v : ℤ) : ℤ := @legendreSym p ⟨hp⟩ v

lemma mulSign {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma signNZ (p : ℕ) [Fact p.Prime] (s : Bool) : (sign s : ZMod p) ≠ 0 := by
  cases s <;> simp [sign]

lemma symbolSign (p : ℕ) (hp : Nat.Prime p) (s : Bool) :
    symbol p hp (sign s) = 1 ∨ symbol p hp (sign s) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact legendreSym.eq_one_or_neg_one (p := p) (signNZ p s)

lemma localFactor (p : ℕ) (hp : Nat.Prime p) (s : Bool) (q : ℕ) (h : ¬ p ∣ q)
    (P : Prop) [Decidable P] :
    1 + ((if P then -1 else 1) * symbol p hp (sign s)) * symbol p hp (q : ℤ) =
      if (P ↔ ¬ IsSquare ((sign s * (q : ℤ) : ℤ) : ZMod p)) then 2 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : ((sign s * (q : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    exact mul_ne_zero (signNZ p s) (mt (ZMod.natCast_eq_zero_iff q p).mp h)
  unfold symbol
  rw [mul_assoc, ← legendreSym.mul (p := p)]
  have neg := legendreSym.eq_neg_one_iff (p := p) (a := sign s * (q : ℤ))
  simp only [← neg]
  rcases legendreSym.eq_one_or_neg_one (p := p) nz with he | he <;>
    by_cases hP : P <;> simp [he, hP]

/-- Expanding one binary choice per index gives the powerset sum. -/
lemma factor {m : ℕ} (A B : Bool → ℤ) (C : Fin m → ℤ)
    (a b : Bool → ℤ) (c : Fin m → ℤ) :
    (∑ x : Bool × Bool × Finset (Fin m),
      (A x.1 * B x.2.1 * (∏ i ∈ x.2.2, C i)) *
        (a x.1 * b x.2.1 * (∏ i ∈ x.2.2, c i))) =
    ((∑ e : Bool, A e * a e) * (∑ e : Bool, B e * b e)) * ∏ i, (1 + C i * c i) := by
  rw [Fintype.sum_prod_type, Finset.prod_one_add, Finset.powerset_univ,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have mid : A e * a e * (∑ f, B f * b f) = ∑ f, A e * a e * (B f * b f) :=
    Finset.mul_sum _ _ _
  rw [Fintype.sum_prod_type, mid, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma allFactors {m : ℕ} (C c : Fin m → ℤ) (P : Fin m → Prop)
    [DecidablePred P] (h : ∀ i, 1 + C i * c i = if P i then 2 else 0) :
    (∏ i, (1 + C i * c i)) = if ∀ i, P i then (2 : ℤ)^m else 0 := by
  simp_rw [h]
  rw [Finset.prod_ite_zero]
  simp

end

theorem claim : (letI := Classical.propDecidable;
(∀ (m : ℕ) (p : Fin m → ℕ) (hp : ∀ i : Fin m, Nat.Prime (p i)),
  (∀ i : Fin m, p i ≠ 2) →
  let chi4 : Bool → ℕ → ℤ := fun e₁ q => if e₁ ∧ q % 4 = 3 then -1 else 1
  let chi8 : Bool → ℕ → ℤ := fun e₂ q => if e₂ ∧ (q % 8 = 3 ∨ q % 8 = 5) then -1 else 1
  let chi : Bool → Bool → Finset (Fin m) → ℕ → ℤ := fun e₁ e₂ S q =>
    chi4 e₁ q * chi8 e₂ q * S.prod (fun i => @legendreSym (p i) ⟨hp i⟩ (q : ℤ))
  ∀ (σ : Bool) (r₈ : Fin 4) (F : Finset (Fin m)),
    let sgn : ℤ := if σ then -1 else 1
    ∃ c : Bool → Bool → Finset (Fin m) → ℤ,
      (∀ e₁ e₂ S, c e₁ e₂ S = 1 ∨ c e₁ e₂ S = -1) ∧
      ∀ q : ℕ, q % 2 = 1 → (∀ i : Fin m, ¬ (p i ∣ q)) →
        (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
          (fun x => c x.1 x.2.1 x.2.2 * chi x.1 x.2.1 x.2.2 q) =
          if ((sgn * (q : ℤ) : ℤ) : ZMod 8) = ((2 * r₈.val + 1 : ℕ) : ZMod 8) ∧
             (∀ i : Fin m, i ∈ F ↔ ¬ IsSquare ((sgn * (q : ℤ) : ℤ) : ZMod (p i)))
          then 4 * (2 : ℤ) ^ m
          else 0)) := by
  dsimp only
  intro m p hp _ s r F
  let A := fun e => c4 e (target s r)
  let B := fun e => c8 e (target s r)
  let C := fun i : Fin m => (if i ∈ F then -1 else 1) * symbol (p i) (hp i) (sign s)
  refine ⟨fun e f S => A e * B f * ∏ i ∈ S, C i, ?_, ?_⟩
  · intro e f S
    apply mulSign
    · apply mulSign
      · unfold A c4
        split <;> simp
      · unfold B c8
        split <;> simp
    · apply Finset.prod_induction C (fun v => v = 1 ∨ v = -1)
      · exact fun _ _ => mulSign
      · exact Or.inl rfl
      · intro i _
        apply mulSign _ (symbolSign (p i) (hp i) s)
        split <;> simp
  · intro q hq hnot
    let c := fun i : Fin m => symbol (p i) (hp i) (q : ℤ)
    let P := fun i : Fin m => i ∈ F ↔ ¬ IsSquare ((sign s * (q : ℤ) : ℤ) : ZMod (p i))
    have loc : ∀ i, 1 + C i * c i = if P i then 2 else 0 :=
      fun i => localFactor (p i) (hp i) s q (hnot i) (i ∈ F)
    have proj := factor A B C (fun e => c4 e q) (fun e => c8 e q) c
    unfold A B at proj
    rw [eight s r q hq, allFactors C c P loc] at proj
    have joint (U V : Prop) [Decidable U] [Decidable V] :
        (if U then (4 : ℤ) else 0) * (if V then (2 : ℤ)^m else 0) =
          if U ∧ V then 4 * (2 : ℤ)^m else 0 := by
      by_cases u : U <;> by_cases v : V <;> simp [u, v]
    rw [joint] at proj
    refine Eq.trans ?_ (Eq.trans proj ?_)
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A, B, c, c4, c8, symbol]
      split_ifs <;> rfl
    · unfold P sign
      split_ifs <;> rfl

end ChiBasis

namespace ChiRemainder

theorem claim : (letI := Classical.propDecidable;
(∀ x : ℝ, 2 ≤ x →
  let S : Finset ℕ := (Finset.range (Nat.floor x + 1)).filter
    (fun n => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ n = p ^ k)
  0 ≤ S.sum (fun n => Real.log (Nat.minFac n : ℝ)) ∧
  S.sum (fun n => Real.log (Nat.minFac n : ℝ)) ≤ 2 * Real.sqrt x * Real.log x)) := by
  classical
  intro x hx S
  constructor
  · exact Finset.sum_nonneg fun n _ =>
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.minFac_pos n))
  refine le_trans ?_ ((le_abs_self _).trans
    (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)))
  conv_rhs =>
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
  let g : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0
  calc
    _ = ∑ n ∈ S, g n := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      obtain ⟨p, k, hp, hk, rfl⟩ := (Finset.mem_filter.mp hn).2
      have kn : k ≠ 0 := by omega
      unfold g
      rw [ite_eq_right (Nat.Prime.not_prime_pow hk), sub_zero,
        ArithmeticFunction.vonMangoldt_apply_pow kn,
        ArithmeticFunction.vonMangoldt_apply_prime hp, hp.pow_minFac kn]
    _ ≤ ∑ n ∈ Finset.Icc 0 (Nat.floor x), g n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ
          (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)⟩
      · intro n _ _
        unfold g
        split
        · rename_i hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
        · rw [sub_zero]
          exact ArithmeticFunction.vonMangoldt_nonneg

end ChiRemainder

namespace ChiAbel

open Finset MeasureTheory
open scoped Classical

private noncomputable def coeff (C : ℕ → Prop) (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ C n then Real.log n else 0

private noncomputable def theta (C : ℕ → Prop) (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, coeff C n

private noncomputable def f : ℝ → ℝ := fun x => (Real.log x)⁻¹

private lemma support_eq (C : ℕ → Prop) (N : ℕ) :
    (Icc 0 N).filter (fun n => 2 ≤ n ∧ C n) = (Icc 2 N).filter C := by
  ext n
  simp only [mem_filter, mem_Icc, Nat.zero_le, true_and]
  tauto

private lemma theta_eq (C : ℕ → Prop) (u : ℝ) :
    theta C u = ∑ n ∈ (Icc 2 ⌊u⌋₊).filter C, Real.log n := by
  unfold theta coeff
  rw [← sum_filter, support_eq]

private lemma weighted (C : ℕ → Prop) (t : ℝ) :
    ∑ n ∈ Icc 0 ⌊t⌋₊, f n * coeff C n =
      (((Icc 2 ⌊t⌋₊).filter C).card : ℝ) := by
  simp only [coeff, mul_ite, mul_zero]
  rw [← sum_filter, support_eq]
  calc
    _ = ∑ _n ∈ (Icc 2 ⌊t⌋₊).filter C, (1 : ℝ) := by
      refine sum_congr rfl fun n hn => ?_
      have hn2 := (mem_Icc.mp (mem_filter.mp hn).1).1
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      exact inv_mul_cancel₀ (Real.log_pos hn1).ne'
    _ = _ := by simp

private lemma differentiable {t u : ℝ} (hu : u ∈ Set.Icc 2 t) :
    DifferentiableAt ℝ f u := by
  have := hu.1
  exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)

private lemma integrable (t : ℝ) : IntegrableOn (deriv f) (Set.Icc 2 t) := by
  unfold f
  rw [Real.deriv_inv_log]
  refine ContinuousOn.integrableOn_Icc fun u hu => ContinuousAt.continuousWithinAt ?_
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hl : Real.log u ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [hu.1])).ne'
  fun_prop

/-- Zero coefficients at 0 and 1 give the lower endpoint 2, including its possible jump. -/
private lemma abel (C : ℕ → Prop) {t : ℝ} (ht : 2 ≤ t) :
    (((Icc 2 ⌊t⌋₊).filter C).card : ℝ) =
      f t * theta C t - ∫ u in (2 : ℝ)..t, deriv f u * theta C u := by
  rw [← weighted, intervalIntegral.integral_of_le ht]
  exact sum_mul_eq_sub_integral_mul₁ (coeff C) (f := f)
    (by simp [coeff]) (by simp [coeff]) t (fun _ hu => differentiable hu) (integrable t)

private lemma smooth {t : ℝ} (ht : 2 ≤ t) :
    (∫ u in (2 : ℝ)..t, (1 : ℝ) / Real.log u) =
      f t * t - f 2 * 2 - ∫ u in (2 : ℝ)..t, deriv f u * u := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 2) (b := t) (u := f) (u' := deriv f)
    (v := fun u : ℝ => u) (v' := fun _ => (1 : ℝ))
    (fun x hx => (differentiable (t := t) (by rwa [Set.uIcc_of_le ht] at hx)).hasDerivAt)
    (fun x _ => hasDerivAt_id' x)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (integrable t))
    intervalIntegrable_const
  simpa only [mul_one, one_div, f] using h

private lemma equation (C : ℕ → Prop) (δ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    (((Icc 2 ⌊t⌋₊).filter C).card : ℝ) - δ * (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) =
      (theta C t - δ * t) / Real.log t + 2 * δ / Real.log 2 +
        ∫ u in (2 : ℝ)..t, (theta C u - δ * u) / (u * Real.log u ^ 2) := by
  have ha : IntervalIntegrable (fun u => deriv f u * theta C u) volume 2 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_mul_sum_Icc (coeff C) (m := 0) zero_le_two (integrable t))
  have hf : IntervalIntegrable (deriv f) volume 2 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (integrable t)
  have hb : IntervalIntegrable (fun u => δ * (deriv f u * u)) volume 2 t :=
    (hf.mul_continuousOn continuousOn_id).const_mul δ
  have hs : (fun u => (theta C u - δ * u) / (u * Real.log u ^ 2)) =
      (fun u => δ * (deriv f u * u) - deriv f u * theta C u) := by
    funext u
    unfold f
    rw [Real.deriv_inv_log_apply]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [abel C ht, smooth ht, hs, intervalIntegral.integral_sub hb ha,
    intervalIntegral.integral_const_mul]
  simp only [f, div_eq_mul_inv]
  ring

private lemma transfer {t δ : ℝ} (ht : 2 ≤ t) (hδ : 0 < δ) (θ E : ℝ → ℝ)
    (hE : ContinuousOn E (Set.Icc 2 t))
    (hb : ∀ u ∈ Set.Icc (2 : ℝ) t, |θ u - δ * u| ≤ E u) :
    |(θ t - δ * t) / Real.log t + 2 * δ / Real.log 2 +
      ∫ u in (2 : ℝ)..t, (θ u - δ * u) / (u * Real.log u ^ 2)| ≤
    E t / Real.log t + 2 * δ / Real.log 2 +
      ∫ u in (2 : ℝ)..t, E u / (u * Real.log u ^ 2) := by
  have hl := Real.log_pos (show 1 < t by linarith)
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hl]
      exact div_le_div_of_nonneg_right (hb t ⟨ht, le_rfl⟩) hl.le
    · exact le_of_eq (abs_of_pos (by positivity))
  · rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le ht
    · refine Filter.Eventually.of_forall fun u hu => ?_
      have hu0 : 0 < u := by linarith [hu.1]
      have hd : 0 ≤ u * Real.log u ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hd]
      exact div_le_div_of_nonneg_right (hb u ⟨hu.1.le, hu.2⟩) hd
    · refine ContinuousOn.intervalIntegrable_of_Icc ht (hE.div ?_ ?_)
      · intro u hu
        have hu0 : u ≠ 0 := by linarith [hu.1]
        exact ContinuousAt.continuousWithinAt (by fun_prop)
      · intro u hu
        have hu0 : 0 < u := by linarith [hu.1]
        have hlog : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
        positivity

theorem claim : (letI := Classical.propDecidable;
(∀ (C : ℕ → Prop) (δ t : ℝ), 0 < δ → 2 ≤ t →
  let πC : ℝ → ℝ := fun u => (((Finset.Icc 2 (Nat.floor u)).filter C).card : ℝ)
  let θC : ℝ → ℝ := fun u =>
    ((Finset.Icc 2 (Nat.floor u)).filter C).sum (fun n => Real.log (n : ℝ))
  let li : ℝ → ℝ := fun u =>
    intervalIntegral (fun s : ℝ => (1 : ℝ) / Real.log s) (2 : ℝ) u MeasureTheory.volume
  πC t - δ * li t =
    (θC t - δ * t) / Real.log t + 2 * δ / Real.log 2 +
      intervalIntegral (fun u : ℝ => (θC u - δ * u) / (u * (Real.log u) ^ 2))
        (2 : ℝ) t MeasureTheory.volume ∧
  ∀ E : ℝ → ℝ, ContinuousOn E (Set.Icc 2 t) →
    (∀ u ∈ Set.Icc (2 : ℝ) t, |θC u - δ * u| ≤ E u) →
    |πC t - δ * li t| ≤
      E t / Real.log t + 2 * δ / Real.log 2 +
        intervalIntegral (fun u : ℝ => E u / (u * (Real.log u) ^ 2))
          (2 : ℝ) t MeasureTheory.volume)) := by
  intro C δ t hδ ht πC θC li
  have eq := equation C δ ht
  have htC : theta C = θC := funext (theta_eq C)
  rw [htC] at eq
  have main : πC t - δ * li t =
      (θC t - δ * t) / Real.log t + 2 * δ / Real.log 2 +
        ∫ u in (2 : ℝ)..t, (θC u - δ * u) / (u * Real.log u ^ 2) := eq
  refine ⟨main, ?_⟩
  intro E hE hb
  rw [main]
  exact transfer ht hδ θC E hE hb

end ChiAbel

theorem Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi : (letI := Classical.propDecidable;
(∀ (m : ℕ) (p : Fin m → ℕ) (hp : ∀ i : Fin m, Nat.Prime (p i)),
  (∀ i : Fin m, p i ≠ 2) →
  let chi4 : Bool → ℕ → ℤ := fun e₁ q => if e₁ ∧ q % 4 = 3 then -1 else 1
  let chi8 : Bool → ℕ → ℤ := fun e₂ q => if e₂ ∧ (q % 8 = 3 ∨ q % 8 = 5) then -1 else 1
  let chi : Bool → Bool → Finset (Fin m) → ℕ → ℤ := fun e₁ e₂ S q =>
    chi4 e₁ q * chi8 e₂ q * S.prod (fun i => @legendreSym (p i) ⟨hp i⟩ (q : ℤ))
  ∀ (σ : Bool) (r₈ : Fin 4) (F : Finset (Fin m)),
    let sgn : ℤ := if σ then -1 else 1
    ∃ c : Bool → Bool → Finset (Fin m) → ℤ,
      (∀ e₁ e₂ S, c e₁ e₂ S = 1 ∨ c e₁ e₂ S = -1) ∧
      ∀ q : ℕ, q % 2 = 1 → (∀ i : Fin m, ¬ (p i ∣ q)) →
        (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
          (fun x => c x.1 x.2.1 x.2.2 * chi x.1 x.2.1 x.2.2 q) =
          if ((sgn * (q : ℤ) : ℤ) : ZMod 8) = ((2 * r₈.val + 1 : ℕ) : ZMod 8) ∧
             (∀ i : Fin m, i ∈ F ↔ ¬ IsSquare ((sgn * (q : ℤ) : ℤ) : ZMod (p i)))
          then 4 * (2 : ℤ) ^ m
          else 0) ∧
(∀ x : ℝ, 2 ≤ x →
  let S : Finset ℕ := (Finset.range (Nat.floor x + 1)).filter
    (fun n => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ n = p ^ k)
  0 ≤ S.sum (fun n => Real.log (Nat.minFac n : ℝ)) ∧
  S.sum (fun n => Real.log (Nat.minFac n : ℝ)) ≤ 2 * Real.sqrt x * Real.log x) ∧
(∀ (C : ℕ → Prop) (δ t : ℝ), 0 < δ → 2 ≤ t →
  let πC : ℝ → ℝ := fun u => (((Finset.Icc 2 (Nat.floor u)).filter C).card : ℝ)
  let θC : ℝ → ℝ := fun u =>
    ((Finset.Icc 2 (Nat.floor u)).filter C).sum (fun n => Real.log (n : ℝ))
  let li : ℝ → ℝ := fun u =>
    intervalIntegral (fun s : ℝ => (1 : ℝ) / Real.log s) (2 : ℝ) u MeasureTheory.volume
  πC t - δ * li t =
    (θC t - δ * t) / Real.log t + 2 * δ / Real.log 2 +
      intervalIntegral (fun u : ℝ => (θC u - δ * u) / (u * (Real.log u) ^ 2))
        (2 : ℝ) t MeasureTheory.volume ∧
  ∀ E : ℝ → ℝ, ContinuousOn E (Set.Icc 2 t) →
    (∀ u ∈ Set.Icc (2 : ℝ) t, |θC u - δ * u| ≤ E u) →
    |πC t - δ * li t| ≤
      E t / Real.log t + 2 * δ / Real.log 2 +
        intervalIntegral (fun u : ℝ => E u / (u * (Real.log u) ^ 2))
          (2 : ℝ) t MeasureTheory.volume)) := by
  exact ⟨ChiBasis.claim,ChiRemainder.claim,ChiAbel.claim⟩

import Mathlib

namespace RidgeClocksAux

open Finset Real

private def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def X (t x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t

private def O (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => X i x % 2 = 1)

private def W (t x : ℕ) : ℕ := (O t x).card

private def C (x A : ℕ) : Prop :=
  0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x

noncomputable def a : ℝ := Real.log 3 / Real.log 2

noncomputable def D (A x : ℕ) : ℝ := (A : ℝ) - a * (W A x : ℝ)

private def Btm (x A : ℕ) : Prop := C x A ∧ ∀ i < A, x ≤ X i x

private def Cy (z : ℕ × ℕ) : Prop := Btm z.1 z.2

private def K (z : ℕ × ℕ) : ℕ := W z.2 z.1

noncomputable def d (z : ℕ × ℕ) : ℝ := D z.2 z.1

private def g (z : ℕ × ℕ) : ℕ := Nat.gcd z.2 (K z)

@[simp] private lemma X_zero (x : ℕ) : X 0 x = x := rfl

@[simp] private lemma X_succ (t x : ℕ) : X (t + 1) x = T (X t x) := rfl

private lemma X_add (m n x : ℕ) : X (m + n) x = X n (X m x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, X_succ, ih, X_succ]

private lemma X_add' (m n x : ℕ) : X (m + n) x = X m (X n x) := by
  rw [Nat.add_comm, X_add]

private lemma T_pos {y : ℕ} (hy : 0 < y) : 0 < T y := by
  unfold T
  split <;> omega

private lemma X_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < X t x := by
  induction t with
  | zero => simpa using hx
  | succ t ih => rw [X_succ]; exact T_pos ih

private lemma X_succ_even {t x : ℕ} (h : X t x % 2 = 0) : X (t + 1) x = X t x / 2 := by
  rw [X_succ]; unfold T; rw [ite_eq_left h]

private lemma X_succ_odd {t x : ℕ} (h : X t x % 2 = 1) : X (t + 1) x = (3 * X t x + 1) / 2 := by
  rw [X_succ]; unfold T; rw [ite_eq_right (by omega)]

private lemma O_succ (t x : ℕ) :
    O (t + 1) x = if X t x % 2 = 1 then insert t (O t x) else O t x := by
  unfold O
  rw [Finset.range_add_one, Finset.filter_insert]

private lemma not_mem_O_self (t x : ℕ) : t ∉ O t x := by
  intro h
  exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp h).1) (lt_irrefl t)

private lemma W_succ (t x : ℕ) :
    W (t + 1) x = W t x + (if X t x % 2 = 1 then 1 else 0) := by
  unfold W
  rw [O_succ]
  by_cases h : X t x % 2 = 1
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (not_mem_O_self t x), ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

private lemma sum_O_succ (t x : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ O (t + 1) x, f i =
      ∑ i ∈ O t x, f i + (if X t x % 2 = 1 then f t else 0) := by
  rw [O_succ]
  by_cases h : X t x % 2 = 1
  · rw [ite_eq_left h, Finset.sum_insert (not_mem_O_self t x), ite_eq_left h, add_comm]
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

private lemma O_subset_range (t x : ℕ) : O t x ⊆ Finset.range t :=
  Finset.filter_subset _ _

private lemma W_le (t x : ℕ) : W t x ≤ t := by
  unfold W
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range t)

-- log identity

private lemma log_step_even {y : ℕ} (hy : 0 < y) (h : y % 2 = 0) :
    Real.log ((y / 2 : ℕ) : ℝ) - Real.log (y : ℝ) + Real.log 2 = 0 := by
  have hy2 : y = 2 * (y / 2) := by omega
  have hcast : ((y / 2 : ℕ) : ℝ) = (y : ℝ) / 2 := by
    have h2 : (y : ℝ) = 2 * ((y / 2 : ℕ) : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hy2
      push_cast at this
      linarith
    linarith
  rw [hcast]
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  rw [Real.log_div hypos.ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

private lemma log_step_odd {y : ℕ} (hy : 0 < y) (h : y % 2 = 1) :
    Real.log (((3 * y + 1) / 2 : ℕ) : ℝ) - Real.log (y : ℝ)
        + (1 - a) * Real.log 2
      = Real.log (1 + 1 / (3 * (y : ℝ))) := by
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have hcast : (((3 * y + 1) / 2 : ℕ) : ℝ) = (3 * (y : ℝ) + 1) / 2 := by
    have hd : 2 ∣ (3 * y + 1) := by omega
    have h2 : (3 * y + 1 : ℕ) = 2 * ((3 * y + 1) / 2) := by omega
    have hc : ((3 * (y:ℝ) + 1)) = 2 * (((3 * y + 1) / 2 : ℕ) : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h2
      push_cast at this
      linarith
    linarith
  have hlog1 : Real.log (((3 * y + 1) / 2 : ℕ) : ℝ) = Real.log (3 * (y:ℝ) + 1) - Real.log 2 := by
    rw [hcast]
    exact Real.log_div (by positivity) (by norm_num : (2:ℝ) ≠ 0)
  have hlog2 : Real.log (1 + 1 / (3 * (y : ℝ)))
      = Real.log (3 * (y:ℝ) + 1) - Real.log (3 * (y:ℝ)) := by
    have hpos1 : (0:ℝ) < 3 * (y:ℝ) + 1 := by positivity
    have hpos2 : (0:ℝ) < 3 * (y:ℝ) := by positivity
    have heq : (1 + 1 / (3 * (y:ℝ))) = (3 * (y:ℝ) + 1) / (3 * (y:ℝ)) := by
      field_simp
    rw [heq]
    exact Real.log_div hpos1.ne' hpos2.ne'
  have hlog3 : Real.log (3 * (y:ℝ)) = Real.log 3 + Real.log (y:ℝ) := by
    rw [show (3:ℝ) * (y:ℝ) = 3 * y from rfl]
    exact Real.log_mul (by norm_num) hypos.ne'
  rw [hlog1, hlog2, hlog3]
  unfold a
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcoef : (1 - Real.log 3 / Real.log 2) * Real.log 2
      = Real.log 2 - Real.log 3 := by
    field_simp
  rw [hcoef]
  ring

private lemma log_identity (x : ℕ) (hx : 0 < x) (t : ℕ) :
    Real.log (X t x : ℝ) - Real.log (x : ℝ)
        + ((t : ℝ) - (W t x : ℝ) * a) * Real.log 2
      = ∑ i ∈ O t x, Real.log (1 + 1 / (3 * (X i x : ℝ))) := by
  induction t with
  | zero => simp [W, O]
  | succ t ih =>
      have hpos : 0 < X t x := X_pos hx t
      have hW := W_succ t x
      have hsum := sum_O_succ t x (fun i => Real.log (1 + 1 / (3 * (X i x : ℝ))))
      by_cases h : X t x % 2 = 1
      · have hX1 : X (t + 1) x = (3 * X t x + 1) / 2 := X_succ_odd h
        have hW' : W (t + 1) x = W t x + 1 := by rw [hW, ite_eq_left h]
        rw [ite_eq_left h] at hsum
        rw [hX1, hsum, ← ih, hW']
        push_cast
        have hstep := log_step_odd hpos h
        linarith
      · have h0 : X t x % 2 = 0 := by
          have := Nat.mod_lt (X t x) (by norm_num : 0 < 2); omega
        have hX1 : X (t + 1) x = X t x / 2 := X_succ_even h0
        have hW' : W (t + 1) x = W t x := by rw [hW, ite_eq_right h, add_zero]
        rw [ite_eq_right h] at hsum
        rw [hX1, hsum, ← ih, hW']
        push_cast
        have hstep := log_step_even hpos h0
        linarith

private lemma cycle_log (x A : ℕ) (hC : C x A) :
    D A x * Real.log 2 = ∑ i ∈ O A x, Real.log (1 + 1 / (3 * (X i x : ℝ))) := by
  have h := log_identity x hC.1 A
  have hret : X A x = x := hC.2.2.1
  rw [hret] at h
  have hD : D A x = (A : ℝ) - (W A x : ℝ) * a := by
    unfold D; ring
  rw [hD]
  linarith


/-! ### Point counting (adapted from the verified PeakPoints proof) -/

private theorem itinerary_recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a' b' : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a' i r))
    (step : ∀ i x, d * U (i+1) x =
      a' i (U i x % d) * U i x + b' i (U i x % d))
    {n x y : ℕ} (word : ∀ i < n, U i x % d = U i y % d) :
    U 0 x ≡ U 0 y [MOD d^n] := by
  suffices aux : ∀ k i : ℕ, i+k ≤ n → U i x ≡ U i y [MOD d^k] from
    aux n 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro i hi
    have h := (ih (i+1) (by omega)).mul_left' d
    rw [step,step,word i (by omega),← pow_succ'] at h
    exact Nat.ModEq.cancel_left_of_coprime ((unit _ _).pow_left _)
      (Nat.ModEq.add_right_cancel' _ h)

private def itinerary_code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x % 2 = 1)

private theorem itinerary_binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x % 2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : itinerary_code U n x = itinerary_code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z % 2 = 0 then 1 else 3) * U i z + U i z % 2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x % 2 = U i y % 2 := by
    have e : i ∈ itinerary_code U n x ↔ i ∈ itinerary_code U n y := by rw [eq]
    simp only [itinerary_code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := itinerary_recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h

/-- Bernoulli generating function bound for any injective binary encoding. -/
private lemma binaryMoment {s : Finset ℕ} (t : ℕ) (f : ℕ → Finset ℕ)
    (inside : ∀ x ∈ s, f x ⊆ range t) (inj : Set.InjOn f s)
    (b : ℝ) (hb : 0 ≤ b) : (∑ x ∈ s, b^(f x).card) ≤ (1+b)^t := by
  calc
    _ = ∑ v ∈ s.image f, b^v.card :=
      (sum_image (f := fun v => b^v.card) inj).symm
    _ ≤ ∑ v ∈ (range t).powerset, b^v.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hb _)
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_powerset.mpr (inside x hx)
    _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ => b) (range t)).symm

private lemma radicalRate :
    1 < (1 + √3) / √2 ∧ ((1 + √3) / √2)^20 < (2:ℝ)^19 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : √3 ≤ 17321 / 10000 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),a]
    norm_num
  constructor
  · rw [one_lt_div (by positivity)]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sqrt_nonneg 3])
  · have e : ((1+√3)/√2)^2 = 2+√3 := by
      rw [div_pow,b]
      nlinarith
    rw [show 20 = 2*10 from rfl, pow_mul, e]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (add_le_add_right hc 2) 10)
    norm_num

private lemma comparePowers (t w : ℕ) (h : 2^t < 4 * 3^w) : (√2)^t ≤ 2 * (√3)^w := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
    pow_right_comm (√3),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num
  exact_mod_cast h.le

private lemma tailBound :
    ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧
      ∀ t : ℕ, (((Finset.Icc (1 : ℕ) (2 ^ t)).filter
        (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (W t x))).card : ℝ) ≤ 4 * r ^ t := by
  refine ⟨(1 + √3) / √2,radicalRate.1,radicalRate.2,?_⟩
  intro t
  let S := (Icc 1 (2^t)).filter (fun x : ℕ => 2^t < 4*3^(W t x))
  have inj : Set.InjOn (O t) S := by
    intro x hx y hy he
    have h := itinerary_binary X (fun _ => rfl) (fun _ _ => rfl) t (x := x) (y := y) he
    have a := mem_Icc.mp (mem_filter.mp hx).1
    have b := mem_Icc.mp (mem_filter.mp hy).1
    apply h.eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  have moment := binaryMoment t (O t) (fun _ _ => filter_subset _ _) inj (√3) (by positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change S.card * (√2)^t ≤ _
  calc
    _ = ∑ _x ∈ S, (√2)^t := by simp
    _ ≤ ∑ x ∈ S, 2 * (√3)^(O t x).card :=
      sum_le_sum fun x hx => comparePowers _ _ (mem_filter.mp hx).2
    _ = 2 * ∑ x ∈ S, (√3)^(O t x).card := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul (by norm_num) moment (by positivity) (by positivity)

/-- Two-sided growth with rounded odd steps. -/
private lemma trajectoryBounds (T' : ℕ → ℕ) (U : ℕ → ℕ → ℕ)
    (branch : ∀ x, T' x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (start : ∀ x, U 0 x = x) (step : ∀ j x, U (j+1) x = T' (U j x))
    (n x : ℕ) :
    let k := ((range n).filter fun i => U i x % 2 = 1).card
    3^k * x ≤ 2^n * U n x ∧ 2^n * (2*U n x + 1) ≤ 3^k * (2*x + 2^n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    let s := (range n).filter fun i => U i x % 2 = 1
    let m := 3^s.card
    have hm : 1 ≤ m := by unfold m; exact Nat.one_le_pow _ _ (by decide)
    have hd := Nat.mul_le_mul_left (2^n) hm
    have a : m*x ≤ 2^n*U n x := ih.1
    have b : 2^n*(2*U n x+1) ≤ m*(2*x+2^n) := ih.2
    have mem : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
    by_cases h : U n x % 2 = 1
    · have e : 2 * T' (U n x) = 3*U n x+1 := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card+1 := by
        rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem mem]
      dsimp only
      rw [f,pow_succ,pow_succ,step]
      change m*3*x ≤ _ ∧ _ ≤ m*3*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e,Nat.zero_le (2^n)]
    · have e : 2 * T' (U n x) = U n x := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card := by
        rw [range_add_one,filter_insert,ite_eq_right h]
      dsimp only
      rw [f,pow_succ,step]
      change m*x ≤ _ ∧ _ ≤ m*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e]

private theorem peak_points_aux :
    ∃ r c : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < c ∧
      ∀ t : ℕ, ∀ s : Finset ℕ,
        (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ (∃ k : ℕ, k > 0 ∧ X k x = x)) →
        (s.card : ℝ) ≤ c * r ^ t := by
  obtain ⟨r, hr, rate, tail⟩ := tailBound
  let c := 4*r/(r-1)
  have rp : 0 < r := by linarith
  have cp : 0 < c := div_pos (by positivity) (by linarith)
  have eq : c*(r-1) = 4*r := div_mul_cancel₀ _ (by linarith)
  have it (k x) : X k x = T^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change T (X k x) = _
      rw [ih, Function.iterate_succ_apply']
  refine ⟨r,c,hr,rate,cp,?_⟩
  intro t
  induction t with
  | zero =>
    intro s hs
    have one : s.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have a := hs x hx
      have b := hs y hy
      simp only [pow_zero] at a b
      omega
    rw [pow_zero,mul_one]
    apply le_trans (b := (1:ℝ)) (by exact_mod_cast one)
    exact (le_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  | succ n ih =>
    intro s hs
    let t := n+1
    let bad x := 2^t < 4*3^(W t x)
    let good := s.filter fun x => ¬ bad x
    have a : ((s.filter bad).card : ℝ) ≤ 4*r^t := by
      apply le_trans _ (tail t)
      norm_cast
      apply card_le_card
      intro x hx
      obtain ⟨h,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs x h).1,(hs x h).2.1⟩,hb⟩
    have perm (k) : Set.BijOn (X k) {x | ∃ k, k > 0 ∧ X k x = x} {x | ∃ k, k > 0 ∧ X k x = x} := by
      have e : {x | ∃ k, k > 0 ∧ X k x = x} = Function.periodicPts T := by
        ext x
        simp only [Set.mem_ofPred_eq, it, Function.mem_periodicPts, Function.IsPeriodicPt,
          Function.IsFixedPt]
      rw [e, show X k = T^[k] from funext (it k)]
      exact (Function.bijOn_periodicPts T).iterate k
    have b : (good.card : ℝ) ≤ c*r^n := by
      have hp : (good : Set ℕ) ⊆ {x | ∃ k, k > 0 ∧ X k x = x} :=
        fun x h => (hs x (mem_filter.mp h).1).2.2
      rw [← card_image_iff.mpr ((perm t).injOn.mono hp)]
      apply ih
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx',lo⟩ := mem_filter.mp hx
      obtain ⟨p,u,q⟩ := hs x hx'
      refine ⟨X_pos p t,?_,(perm t).mapsTo q⟩
      have tr : 2^t*(2*X t x+1) ≤ 3^(W t x)*(2*x+2^t) :=
        (trajectoryBounds T X (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) t x).2
      have ub : 4 * 3^(W t x) ≤ 2^t := Nat.le_of_not_gt lo
      have e : 2^t*(2*X t x+1) ≤ 2^t*2^t := calc
        _ ≤ _ := tr
        _ ≤ 3^(W t x)*(4*2^t) := Nat.mul_le_mul_left _ (by change x ≤ 2^t at u; omega)
        _ = 4*3^(W t x)*2^t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ub
      have v := Nat.le_of_mul_le_mul_left e (by positivity)
      rw [show 2^t = 2^n * 2 from pow_succ 2 n] at v
      omega
    rw [← card_filter_add_card_filter_not (s := s) bad, Nat.cast_add]
    apply le_trans (add_le_add a b)
    unfold t
    rw [pow_succ]
    nlinarith only [congrArg (· * r^n) eq]


/-! ### Cycle basics and moment bound -/

private lemma X_mul_period {x A : ℕ} (h : X A x = x) (q : ℕ) : X (q * A) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, X_add, ih, h]

private lemma X_mod_period {x A : ℕ} (h : X A x = x) (n : ℕ) : X n x = X (n % A) x := by
  conv_lhs => rw [← Nat.div_add_mod n A]
  rw [X_add, mul_comm A, X_mul_period h]

private lemma btm_ge {x A : ℕ} (h : Btm x A) (n : ℕ) : x ≤ X n x := by
  rw [X_mod_period h.1.2.2.1 n]
  by_cases hn : n % A = 0
  · rw [hn]; simp
  · exact h.2 (n % A) (Nat.mod_lt n h.1.2.1)

private lemma cycle_state_inj {x A : ℕ} (h : Btm x A) :
    Set.InjOn (fun i => X i x) (↑(Finset.range A) : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  change X i x = X j x at heq
  have hmin := h.1.2.2.2
  have hret := h.1.2.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : X (i + (A - j)) x = x := by
      have h1 : X (i + (A - j)) x = X (A - j) (X i x) := X_add i (A - j) x
      have h2 : X (j + (A - j)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hj), hret]
      rw [h1, heq, ← X_add]
      exact h2
    exact hmin (i + (A - j)) (by omega) (by omega) he
  · have he : X (j + (A - i)) x = x := by
      have h1 : X (j + (A - i)) x = X (A - i) (X j x) := X_add j (A - i) x
      have h2 : X (i + (A - i)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hi), hret]
      rw [h1, ← heq, ← X_add]
      exact h2
    exact hmin (j + (A - i)) (by omega) (by omega) he

private lemma period_unique {x A A' : ℕ} (h : C x A) (h' : C x A') : A = A' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h'.2.2.2 A h.2.1 hlt h.2.2.1
  · exact h.2.2.2 A' h'.2.1 hgt h'.2.2.1

private lemma cycle_min_eq {x A x' A' : ℕ} (h : Btm x A) (h' : Btm x' A')
    {i j : ℕ} (hi : i < A) (hj : j < A') (heq : X i x = X j x') : x = x' := by
  have e1 : x' = X (i + (A' - j)) x := by
    have h'1 : X (A' - j) (X j x') = x' := by
      rw [← X_add j (A' - j), Nat.add_sub_of_le (le_of_lt hj), h'.1.2.2.1]
    calc x' = X (A' - j) (X j x') := h'1.symm
      _ = X (A' - j) (X i x) := by rw [← heq]
      _ = X (i + (A' - j)) x := (X_add i (A' - j) x).symm
  have e2 : x = X (j + (A - i)) x' := by
    have h1 : X (A - i) (X i x) = x := by
      rw [← X_add i (A - i), Nat.add_sub_of_le (le_of_lt hi), h.1.2.2.1]
    calc x = X (A - i) (X i x) := h1.symm
      _ = X (A - i) (X j x') := by rw [heq]
      _ = X (j + (A - i)) x' := (X_add j (A - i) x').symm
  have hle1 : x ≤ x' := by rw [e1]; exact btm_ge h (i + (A' - j))
  have hle2 : x' ≤ x := by rw [e2]; exact btm_ge h' (j + (A - i))
  omega

private lemma cycle_D_nonneg {x A : ℕ} (hC : C x A) : 0 ≤ D A x := by
  have hx : 0 < x := hC.1
  have hA : 0 < A := hC.2.1
  have hb := (trajectoryBounds T X (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) A x).1
  rw [hC.2.2.1] at hb
  have hxpos : (0:ℝ) < (x:ℝ) := by exact_mod_cast hx
  have hle : (3:ℝ)^(W A x) ≤ (2:ℝ)^A := by
    have hr : ((3^W A x : ℕ) : ℝ) * (x:ℝ) ≤ ((2^A : ℕ):ℝ) * (x:ℝ) := by exact_mod_cast hb
    have hc := le_of_mul_le_mul_right hr hxpos
    simpa [Nat.cast_pow] using hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (W A x : ℝ) * Real.log 3 ≤ (A : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow, Real.log_pow] at this
  unfold D a
  have h2 : (Real.log 3 / Real.log 2) * (W A x : ℝ) ≤ (A : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog2]
    linarith
  linarith

private lemma cycle_K_pos {x A : ℕ} (hC : C x A) : 1 ≤ W A x := by
  by_contra h
  have hK0 : W A x = 0 := by omega
  have hb : 2 ^ A * (2 * X A x + 1) ≤ 3 ^ (W A x) * (2 * x + 2 ^ A) :=
    (trajectoryBounds T X (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) A x).2
  rw [hK0, hC.2.2.1] at hb
  have hx : 0 < x := hC.1
  have hA : 0 < A := hC.2.1
  have hpow : 2 ≤ 2^A := by
    have : 1 ≤ A := by omega
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^A := Nat.pow_le_pow_right (by norm_num) this
  simp only [pow_zero, one_mul] at hb
  nlinarith

private lemma rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpne : p ≠ 0) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow hpne]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsub := Real.rpow_add_le_add_rpow hfa hfs hp0 hp1
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      linarith

private lemma log_term_bound {y : ℕ} (hy : 0 < y) :
    Real.log (1 + 1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (y : ℝ) ^ (-(19/20) : ℝ) := by
  have hyR : (0:ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hpos : 0 < 1 + 1 / (3 * (y : ℝ)) := by positivity
  have hlog_le : Real.log (1 + 1 / (3 * (y : ℝ))) ≤ 1 / (3 * (y : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + 1 / (3 * (y : ℝ))) :=
    Real.log_nonneg (by linarith [show (0:ℝ) ≤ 1 / (3 * (y : ℝ)) by positivity])
  have hp0 : (0:ℝ) ≤ 19/20 := by norm_num
  have h1 : Real.log (1 + 1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) :=
    Real.rpow_le_rpow hlog_nn hlog_le hp0
  have hle : 1 / (3 * (y : ℝ)) ≤ 1 / (y : ℝ) := by
    apply one_div_le_one_div_of_le hyR
    linarith
  have h2 : (1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (1 / (y : ℝ)) ^ (19/20 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle hp0
  have h3 : (1 / (y : ℝ)) ^ (19/20 : ℝ) = (y : ℝ) ^ (-(19/20) : ℝ) := by
    rw [one_div, Real.inv_rpow hyR.le, ← Real.rpow_neg hyR.le]
  linarith

private lemma cycle_moment_ineq {z : ℕ × ℕ} (hz : Cy z) :
    (d z) ^ (19/20 : ℝ) ≤ (Real.log 2) ^ (-(19/20 : ℝ)) *
      ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
  set x := z.1 with hxdef
  set A := z.2 with hAdef
  have hC : C x A := hz.1
  have hx : 0 < x := hC.1
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcyc := cycle_log x A hC
  set e : ℕ → ℝ := fun i => Real.log (1 + 1 / (3 * (X i x : ℝ))) with hedef
  have he_nonneg : ∀ i ∈ O A x, 0 ≤ e i := by
    intro i _
    apply Real.log_nonneg
    have : (0:ℝ) ≤ 1 / (3 * (X i x : ℝ)) := by positivity
    linarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ O A x, e i := Finset.sum_nonneg he_nonneg
  have hd : d z = (∑ i ∈ O A x, e i) / Real.log 2 := by
    have hdz : d z = D A x := rfl
    rw [hdz]
    rw [eq_div_iff hlog2.ne']
    linarith
  have hp0 : (0:ℝ) ≤ 19/20 := by norm_num
  have hp1 : (19/20 : ℝ) ≤ 1 := by norm_num
  have hpne : (19/20 : ℝ) ≠ 0 := by norm_num
  have hdr : (d z) ^ (19/20 : ℝ) =
      (∑ i ∈ O A x, e i) ^ (19/20 : ℝ) * (Real.log 2) ^ (-(19/20) : ℝ) := by
    rw [hd, Real.div_rpow hsum_nonneg hlog2.le (19/20), div_eq_mul_inv,
      ← Real.rpow_neg hlog2.le (19/20)]
  rw [hdr]
  have hsub := rpow_sum_le (O A x) e he_nonneg hp0 hp1 hpne
  have hstep : ∑ i ∈ O A x, e i ^ (19/20 : ℝ) ≤
      ∑ i ∈ O A x, ((X i x : ℕ) : ℝ) ^ (-(19/20) : ℝ) :=
    Finset.sum_le_sum (fun i hi => log_term_bound (X_pos hx i))
  calc (∑ i ∈ O A x, e i) ^ (19/20 : ℝ) * (Real.log 2) ^ (-(19/20) : ℝ)
      ≤ (∑ i ∈ O A x, e i ^ (19/20 : ℝ)) * (Real.log 2) ^ (-(19/20) : ℝ) := by
        apply mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hlog2.le _)
    _ ≤ (∑ i ∈ O A x, ((X i x : ℕ) : ℝ) ^ (-(19/20) : ℝ)) * (Real.log 2) ^ (-(19/20) : ℝ) := by
        apply mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hlog2.le _)
    _ = (Real.log 2) ^ (-(19/20) : ℝ) *
          ∑ i ∈ O A x, ((X i x : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by ring


private lemma geom_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ) :
    ∑ t ∈ Finset.range L, q ^ t ≤ 1 / (1 - q) := by
  have h1 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t = 1 - q ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have h2 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t ≤ 1 := by
    rw [h1]
    have : 0 ≤ q ^ L := pow_nonneg hq0 L
    linarith
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos]
  linarith [mul_comm (1 - q) (∑ t ∈ Finset.range L, q ^ t)]

private lemma sum_rpow_le_of_periodic :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Finset ℕ,
      (∀ y ∈ Y, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X k y = y) →
      ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ C := by
  obtain ⟨r, c, hr1, hr20, hcpos, hcount⟩ := peak_points_aux
  have hrpos : 0 < r := by linarith
  have h2p : (0:ℝ) < (2:ℝ) ^ (19/20 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let q : ℝ := r * (2:ℝ) ^ (-(19/20 : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have h2pow : ((2:ℝ) ^ (19/20 : ℝ)) ^ 20 = (2:ℝ)^19 := by
    rw [← Real.rpow_natCast ((2:ℝ) ^ (19/20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq1 : q < 1 := by
    have hpow : r ^ 20 < ((2:ℝ) ^ (19/20 : ℝ)) ^ 20 := by
      rw [h2pow]; exact hr20
    have hrlt : r < (2:ℝ) ^ (19/20 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 20 h2p.le hpow
    have hqeq : q = r / (2:ℝ) ^ (19/20 : ℝ) := by
      dsimp [q]
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    rw [hqeq, div_lt_one h2p]
    exact hrlt
  have hCpos : 0 < c * r / (1 - q) := by positivity
  refine ⟨c * r / (1 - q), hCpos, ?_⟩
  intro Y hY
  let B := Y.sup id
  let L := Nat.log2 B + 1
  let sh : ℕ → Finset ℕ := fun t => Y.filter (fun y => 2^t ≤ y ∧ y < 2^(t+1))
  have hBL : B < 2^L := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
    rw [← Nat.log2_eq_log_two] at h
    simpa [L] using h
  have hYeq : Y = (Finset.range L).biUnion sh := by
    apply Finset.Subset.antisymm
    · intro y hy
      have hyB : y ≤ B := Finset.le_sup (f := id) hy
      have hypos : 0 < y := (hY y hy).1
      have hyL : y < 2^L := lt_of_le_of_lt hyB hBL
      have hlow : 2^(Nat.log2 y) ≤ y := Nat.log2_self_le (by omega)
      have hhigh : y < 2^((Nat.log2 y) + 1) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
        rwa [← Nat.log2_eq_log_two] at h
      have hltL : Nat.log2 y < L := by
        by_contra hge
        have hge' : L ≤ Nat.log2 y := by omega
        have h2 := (Nat.le_log2 (n := y) (k := L) (by omega)).mp hge'
        omega
      exact Finset.mem_biUnion.mpr ⟨Nat.log2 y, Finset.mem_range.mpr hltL,
        Finset.mem_filter.mpr ⟨hy, hlow, hhigh⟩⟩
    · intro y hy
      obtain ⟨t, _, hyt⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hyt).1
  have hdisj : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint sh := by
    intro t ht s hs hne
    show Disjoint (sh t) (sh s)
    rw [Finset.disjoint_left]
    intro y hyt hys
    simp only [Finset.mem_coe, Finset.mem_range] at ht hs
    simp only [sh, Finset.mem_filter] at hyt hys
    rcases lt_or_gt_of_ne hne with hts | hst
    · have h1 : 2^(t+1) ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 : 2^(s+1) ≤ 2^t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsum_eq : ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) =
      ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := by
    conv_lhs => rw [hYeq]
    exact Finset.sum_biUnion hdisj
  have hconv : ∀ t : ℕ, ((2:ℝ)^t) ^ (-(19/20 : ℝ)) = ((2:ℝ)^(-(19/20 : ℝ)))^t := by
    intro t
    have h1 : ((2:ℝ)^t) ^ (-(19/20 : ℝ)) = (2:ℝ) ^ ((t:ℝ) * (-(19/20 : ℝ))) := by
      rw [← Real.rpow_natCast (2:ℝ) t, ← Real.rpow_mul (by norm_num)]
    have h2 : ((2:ℝ)^(-(19/20 : ℝ)))^t = (2:ℝ) ^ ((-(19/20 : ℝ)) * (t:ℝ)) := by
      rw [← Real.rpow_natCast ((2:ℝ)^(-(19/20 : ℝ))) t, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2]
    congr 1
    ring
  have hshell : ∀ t ∈ Finset.range L,
      ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ c * r * q ^ t := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp ht
    have hcard : ((sh t).card : ℝ) ≤ c * r^(t+1) := by
      apply hcount (t+1) (sh t)
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
      obtain ⟨hy1, hper⟩ := hY y hyY
      refine ⟨by omega, ?_, hper⟩
      have : y < 2^(t+1) := (Finset.mem_filter.mp hy).2.2
      omega
    have hterm : ∀ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2:ℝ)^(-(19/20 : ℝ)))^t := by
      intro y hy
      have h2t : (2:ℝ)^t ≤ (y:ℝ) := by
        have h : 2^t ≤ y := (Finset.mem_filter.mp hy).2.1
        exact_mod_cast h
      have hpos : (0:ℝ) < (2:ℝ)^t := by positivity
      have hle : (y:ℝ) ^ (-(19/20 : ℝ)) ≤ ((2:ℝ)^t) ^ (-(19/20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos h2t (by norm_num)
      rwa [hconv t] at hle
    calc ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ))
        ≤ ∑ y ∈ sh t, ((2:ℝ)^(-(19/20 : ℝ)))^t := Finset.sum_le_sum hterm
      _ = ((sh t).card : ℝ) * ((2:ℝ)^(-(19/20 : ℝ)))^t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c * r^(t+1)) * ((2:ℝ)^(-(19/20 : ℝ)))^t := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = c * r * q ^ t := by
          have hrp : r^(t+1) = r * r^t := by rw [pow_succ]; ring
          rw [hrp, mul_pow]
          ring
  calc ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ))
      = ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := hsum_eq
    _ ≤ ∑ t ∈ Finset.range L, c * r * q ^ t := Finset.sum_le_sum hshell
    _ = c * r * ∑ t ∈ Finset.range L, q ^ t := by rw [Finset.mul_sum]
    _ ≤ c * r * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left (geom_range_le hq0 hq1 L) (by positivity)
    _ = c * r / (1 - q) := by ring

private lemma sum_image_pair_le (S : Finset (ℕ × ℕ)) (hS : ∀ z ∈ S, Cy z) :
    ∑ t ∈ (S.image (fun z : ℕ × ℕ => (z.2, K z)) : Finset (ℕ × ℕ)),
        (((t.1 : ℕ) : ℝ) - a * ((t.2 : ℕ) : ℝ)) ^ (19/20 : ℝ)
      ≤ ∑ z ∈ S, (d z) ^ (19/20 : ℝ) := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S) (t := S.image (fun z : ℕ × ℕ => (z.2, K z)))
      (g := fun z : ℕ × ℕ => (z.2, K z))
      (f := fun z : ℕ × ℕ => ((z.2 : ℝ) - a * (K z : ℝ)) ^ (19/20 : ℝ))
      (fun i hi => Finset.mem_image_of_mem _ hi)
  have hdb : ∀ z ∈ S, ((z.2 : ℝ) - a * (K z : ℝ)) ^ (19/20 : ℝ) = (d z) ^ (19/20 : ℝ) := by
    intro z hz; rfl
  rw [Finset.sum_congr rfl (fun i hi => hdb i hi)] at hfib
  rw [← hfib]
  apply Finset.sum_le_sum
  intro j hj
  have hconst : ∀ i ∈ S.filter (fun i : ℕ × ℕ => (i.2, K i) = j),
      ((i.2 : ℝ) - a * (K i : ℝ)) ^ (19/20 : ℝ) = ((j.1 : ℝ) - a * (j.2 : ℝ)) ^ (19/20 : ℝ) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have h1 : i.2 = j.1 := congrArg Prod.fst h
    have h2 : K i = j.2 := congrArg Prod.snd h
    rw [← h1, ← h2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hne : (S.filter (fun i : ℕ × ℕ => (i.2, K i) = j)).Nonempty := by
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, Finset.mem_filter.mpr ⟨hiS, rfl⟩⟩
  have hcard : (1:ℝ) ≤ ((S.filter (fun i : ℕ × ℕ => (i.2, K i) = j)).card : ℝ) := by
    exact_mod_cast hne.card_pos
  have hfnn : 0 ≤ ((j.1 : ℝ) - a * (j.2 : ℝ)) ^ (19/20 : ℝ) := by
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hj
    exact Real.rpow_nonneg (cycle_D_nonneg (hS i hiS).1) _
  calc ((j.1 : ℝ) - a * (j.2 : ℝ)) ^ (19/20 : ℝ)
      = 1 * ((j.1 : ℝ) - a * (j.2 : ℝ)) ^ (19/20 : ℝ) := by ring
    _ ≤ ((S.filter (fun i : ℕ × ℕ => (i.2, K i) = j)).card : ℝ) *
          ((j.1 : ℝ) - a * (j.2 : ℝ)) ^ (19/20 : ℝ) := by
        apply mul_le_mul_of_nonneg_right hcard hfnn


private lemma moment_bound :
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) →
      ∑ z ∈ S, (d z) ^ (19/20 : ℝ) ≤ V := by
  obtain ⟨Cm, hCmpos, hCm⟩ := sum_rpow_le_of_periodic
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Cm * (Real.log 2) ^ (-(19/20 : ℝ)), by positivity, ?_⟩
  intro S hS
  have hstep1 : ∑ z ∈ S, (d z) ^ (19/20 : ℝ) ≤
      ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ)) :=
    Finset.sum_le_sum (fun z hz => cycle_moment_ineq (hS z hz))
  have hstep2 : ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ))
      = (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ z ∈ S, ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ)) := by
    rw [Finset.mul_sum]
  have hdouble : ∑ z ∈ S, ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ)) ≤ Cm := by
    let I : Finset ((z : ℕ × ℕ) × ℕ) := S.sigma (fun z => O z.2 z.1)
    let phi : ((z : ℕ × ℕ) × ℕ) → ℕ := fun x => X x.2 x.1.1
    let psi : ℕ → ℝ := fun y => (y : ℝ) ^ (-(19/20 : ℝ))
    have hsum1 : ∑ x ∈ I, psi (phi x) =
        ∑ z ∈ S, ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ)) := by
      have := Finset.sum_sigma S (fun z : ℕ × ℕ => O z.2 z.1) (fun x => psi (phi x))
      simpa [I, psi, phi] using this
    have hinj : Set.InjOn phi ↑I := by
      intro x hx y hy heq
      obtain ⟨z, i⟩ := x
      obtain ⟨z', j⟩ := y
      simp only [Finset.mem_coe, I, Finset.mem_sigma] at hx hy
      obtain ⟨hzS, hiO⟩ := hx
      obtain ⟨hz'S, hjO⟩ := hy
      have hi : i < z.2 := Finset.mem_range.mp (Finset.mem_filter.mp hiO).1
      have hj : j < z'.2 := Finset.mem_range.mp (Finset.mem_filter.mp hjO).1
      have hBz : Btm z.1 z.2 := hS z hzS
      have hBz' : Btm z'.1 z'.2 := hS z' hz'S
      obtain ⟨hzCo, hminz⟩ := hBz
      obtain ⟨hzCo', hminz'⟩ := hBz'
      have heq' : X i z.1 = X j z'.1 := heq
      have hxeq : z.1 = z'.1 := cycle_min_eq ⟨hzCo, hminz⟩ ⟨hzCo', hminz'⟩ hi hj heq'
      have hAeq : z.2 = z'.2 := by
        rw [← hxeq] at hzCo'
        exact period_unique hzCo hzCo'
      have hzz : z = z' := by
        cases z; cases z'; simp_all
      subst hzz
      have hij : i = j := by
        have hin := cycle_state_inj (h := (⟨hzCo, hminz⟩ : Btm z.1 z.2))
        apply hin
        · simp [hi]
        · simp [hj]
        · exact heq'
      subst hij
      rfl
    have hYper : ∀ y ∈ I.image phi, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X k y = y := by
      intro y hy
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, i⟩ := x
      simp only [I, Finset.mem_sigma] at hxI
      obtain ⟨hzS, hiO⟩ := hxI
      have hBz : Btm z.1 z.2 := hS z hzS
      obtain ⟨hzCo, hminz⟩ := hBz
      obtain ⟨hx0, hA0, hret0, hmin0⟩ := hzCo
      refine ⟨X_pos hx0 i, ⟨z.2, hA0, ?_⟩⟩
      change X z.2 (X i z.1) = X i z.1
      rw [← X_add i z.2 z.1, X_add' i z.2 z.1, hret0]
    calc ∑ z ∈ S, ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ))
        = ∑ x ∈ I, psi (phi x) := hsum1.symm
      _ = ∑ y ∈ I.image phi, psi y := (Finset.sum_image hinj).symm
      _ ≤ Cm := hCm (I.image phi) hYper
  calc ∑ z ∈ S, (d z) ^ (19/20 : ℝ)
      ≤ ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
          ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ)) := hstep1
    _ = (Real.log 2) ^ (-(19/20 : ℝ)) *
          ∑ z ∈ S, ∑ i ∈ O z.2 z.1, ((X i z.1 : ℕ) : ℝ) ^ (-(19/20 : ℝ)) := hstep2
    _ ≤ (Real.log 2) ^ (-(19/20 : ℝ)) * Cm :=
        mul_le_mul_of_nonneg_left hdouble (Real.rpow_nonneg hlog2.le _)
    _ = Cm * (Real.log 2) ^ (-(19/20 : ℝ)) := by ring


private lemma sector_bound {ι : Type} (S : Finset ι) (U V : ι → ℝ) (A B : ℝ)
    (ha : 0 < A) (hb : 0 < B)
    (h : ∀ x ∈ S, 0 < U x ∧ U x ≤ A ∧ 0 ≤ V x ∧ A*V x ≤ B*U x)
    (det : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      V x*U y+1 ≤ V y*U x ∨ V y*U x+1 ≤ V x*U y) :
    (S.card : ℝ) ≤ A*B+1 := by
  let f := fun x => A^2 * V x / U x
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : V x*U y+1 ≤ V y*U x) :
      ⌊f x⌋₊ < ⌊f y⌋₊ := by
    obtain ⟨px,qx,vx,_⟩ := h x hx
    obtain ⟨py,qy,_,_⟩ := h y hy
    have z : f x+1 ≤ f y := by
      dsimp [f]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg A),
        mul_le_mul qx qy py.le ha.le]
    have w := Nat.floor_le (show 0 ≤ f x from div_nonneg (mul_nonneg (sq_nonneg _) vx) px.le)
    exact_mod_cast (by linarith [Nat.lt_floor_add_one (f y)] : (⌊f x⌋₊ : ℝ) < ⌊f y⌋₊)
  have c : S.card ≤ (range (⌊A*B⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
    · intro x hx
      obtain ⟨px,_,_,b⟩ := h x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      apply (div_le_iff₀ px).mpr
      nlinarith only [mul_le_mul_of_nonneg_left b ha.le]
    · intro x hx y hy he
      by_contra ne
      rcases det x hx y hy ne with t|t
      · exact (sep x hx y hy t).ne he
      · exact (sep y hy x hx t).ne he.symm
  rw [card_range] at c
  have cc : (S.card : ℝ) ≤ ⌊A*B⌋₊ + (1:ℝ) := by exact_mod_cast c
  linarith [Nat.floor_le (mul_pos ha hb).le]

private lemma ridge_wedge (α R t : ℝ) (hR : 0 < R) (ht : 0 < t) (S : Finset (ℕ × ℕ))
    (h : ∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ R ∧ 0 < (z.1 : ℝ) - α * (z.2 : ℝ) ∧
      (z.1 : ℝ) - α * (z.2 : ℝ) ≤ t)
    (det : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1 * v.2 ≠ v.1 * u.2) :
    (S.card : ℝ) ≤ 2 + 2 * R * t := by
  let k := fun u : ℕ × ℕ => (u.2 : ℝ)
  let b := fun u : ℕ × ℕ => (u.1 : ℝ) - α * k u
  let P := fun u => R*b u ≤ t*k u
  have d (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne : u ≠ v) :
      b u*k v+1 ≤ b v*k u ∨ b v*k u+1 ≤ b u*k v := by
    dsimp [b,k]
    rcases lt_or_gt_of_ne (det u hu v hv ne) with f|f
    · left
      have l : (u.1:ℝ)*v.2+1 ≤ (v.1:ℝ)*u.2 := by exact_mod_cast f
      linarith
    · right
      have l : (v.1:ℝ)*u.2+1 ≤ (u.1:ℝ)*v.2 := by exact_mod_cast f
      linarith
  have a := sector_bound (S.filter P) k b R t hR ht (by
    intro u hu
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨x,y,z,_⟩ := h u hu
    exact ⟨by unfold k; positivity,y,z.le,p⟩)
    (fun u hu v hv => d u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
  have c := sector_bound (S.filter (fun u => ¬ P u)) b k t R ht hR (by
    intro u hu
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨_,_,z,w⟩ := h u hu
    exact ⟨z,w,by unfold k; positivity,(lt_of_not_ge p).le⟩) (by
      intro u hu v hv ne
      rw [mul_comm (k u),mul_comm (k v)]
      exact (d u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 ne).symm)
  rw [← card_filter_add_card_filter_not (s := S) P, Nat.cast_add]
  linarith


private lemma coprime_det_eq {a b c d : ℕ} (hd : 0 < d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (h : a * d = c * b) : a = c ∧ b = d := by
  have hbvd : b ∣ d := by
    apply hab.symm.dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_left b c
  have hdvb : d ∣ b := by
    apply hcd.symm.dvd_of_dvd_mul_left
    rw [← h]
    exact dvd_mul_left d a
  have hbd : b = d := Nat.dvd_antisymm hbvd hdvb
  have hac : a = c := by
    have h' : a * d = c * d := by
      rw [← hbd] at h ⊢
      exact h
    exact Nat.mul_right_cancel hd h'
  exact ⟨hac, hbd⟩

private lemma sum_Icc_inv_sq_le (G B : ℕ) (hG : 0 < G) (hGB : G ≤ B) :
    ∑ gg ∈ Finset.Icc G B, (1:ℝ)/((gg:ℝ)^2) ≤ 2 / (G:ℝ) := by
  have hGpos : (0:ℝ) < (G:ℝ) := by exact_mod_cast hG
  have hstep : ∀ gg ∈ Finset.Icc G B,
      (1:ℝ)/((gg:ℝ)^2) ≤ 2 * (1/(gg:ℝ) - 1/((gg:ℝ)+1)) := by
    intro gg hgg
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hgg
    have hgg1 : (0:ℝ) < (gg:ℝ) := by exact_mod_cast (by omega : 0 < gg)
    have hge1 : (1:ℝ) ≤ (gg:ℝ) := by exact_mod_cast (by omega : 1 ≤ gg)
    have := hgg1
    field_simp
    nlinarith [hgg1, hge1]
  have hsum1 : ∑ gg ∈ Finset.Icc G B, (1:ℝ)/((gg:ℝ)^2) ≤
      ∑ gg ∈ Finset.Icc G B, 2 * (1/(gg:ℝ) - 1/((gg:ℝ)+1)) :=
    Finset.sum_le_sum hstep
  have htel : ∀ n : ℕ, ∑ gg ∈ Finset.Icc G (G + n), (1/(gg:ℝ) - 1/((gg:ℝ)+1))
      = 1/(G:ℝ) - 1/((((G+n : ℕ)) : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
        rw [show G + 0 = G from rfl, Finset.Icc_self, Finset.sum_singleton]
    | succ n ih =>
        rw [show G + (n+1) = G + n + 1 by omega]
        rw [Finset.sum_Icc_succ_top (a := G) (b := G + n) (by omega : G ≤ G + n + 1)]
        rw [ih]
        push_cast
        ring
  have hsum2 : ∑ gg ∈ Finset.Icc G B, 2 * (1/(gg:ℝ) - 1/((gg:ℝ)+1))
      = 2 * (1/(G:ℝ) - 1/((B:ℝ)+1)) := by
    rw [← Finset.mul_sum]
    have hB : B = G + (B - G) := by omega
    conv_lhs => rw [show B = G + (B - G) from hB]
    rw [htel (B - G)]
    simp only [show G + (B - G) = B from by omega]
  calc ∑ gg ∈ Finset.Icc G B, (1:ℝ)/((gg:ℝ)^2)
      ≤ ∑ gg ∈ Finset.Icc G B, 2 * (1/(gg:ℝ) - 1/((gg:ℝ)+1)) := hsum1
    _ = 2 * (1/(G:ℝ) - 1/((B:ℝ)+1)) := hsum2
    _ ≤ 2 / (G:ℝ) := by
        have hBpos : (0:ℝ) < (B:ℝ) := by exact_mod_cast (lt_of_lt_of_le hG hGB)
        have hnn : (0:ℝ) ≤ 1/((B:ℝ)+1) := by positivity
        have : 1/(G:ℝ) - 1/((B:ℝ)+1) ≤ 1/(G:ℝ) := by linarith
        calc 2 * (1/(G:ℝ) - 1/((B:ℝ)+1)) ≤ 2 * (1/(G:ℝ)) := by linarith
          _ = 2 / (G:ℝ) := by ring



private theorem ridge_main :
    ∃ V : ℝ, 0 < V ∧ ∀ B G : ℕ, 0 < G → G ≤ B → ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, Cy z ∧ K z ≤ B ∧ G ≤ g z ∧ (G : ℝ) * (g z : ℝ) ≤ (B : ℝ) * d z) →
      ((S.image (fun z => (z.2, K z))).card : ℝ) ≤
        V * ((B : ℝ) / (G : ℝ)) ^ (19 / 39 : ℝ) := by
  obtain ⟨Vm, hVmpos, hVm⟩ := moment_bound
  refine ⟨Vm + 8, by linarith, ?_⟩
  intro B G hG hGB S hS
  classical
  have hGpos : (0:ℝ) < (G:ℝ) := by exact_mod_cast hG
  have hBpos : (0:ℝ) < (B:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hG hGB : 0 < B)
  have hR0ge1 : (1:ℝ) ≤ (B:ℝ)/(G:ℝ) := by
    rw [le_div_iff₀ hGpos]
    have : (G:ℝ) ≤ (B:ℝ) := by exact_mod_cast hGB
    linarith
  set R0 : ℝ := (B:ℝ)/(G:ℝ) with hR0def
  have hR0pos : 0 < R0 := lt_of_lt_of_le one_pos hR0ge1
  set t0 : ℝ := R0 ^ (-(20/39 : ℝ)) with ht0def
  have ht0pos : 0 < t0 := Real.rpow_pos_of_pos hR0pos _
  have ht0le1 : t0 ≤ 1 := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hR0ge1 (by norm_num : (-(20/39:ℝ)) ≤ 0)
    rw [Real.one_rpow] at h
    exact h
  set dp : ℕ × ℕ → ℝ := fun t => (t.1 : ℝ) - a * (t.2 : ℝ) with hdpdef
  set T : Finset (ℕ × ℕ) := S.image (fun z : ℕ × ℕ => (z.2, K z)) with hTdef
  have hdpd : ∀ z ∈ S, dp (z.2, K z) = d z := by
    intro z hz; rfl
  have hdnn : ∀ t ∈ T, 0 ≤ dp t := by
    intro t ht
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp ht
    rw [hdpd z hzS]
    exact cycle_D_nonneg (hS z hzS).1.1
  have hTdp : ∑ t ∈ T, (dp t) ^ (19/20 : ℝ) ≤ Vm := by
    have h1 := sum_image_pair_le S (fun z hz => (hS z hz).1)
    have h2 := hVm S (fun z hz => (hS z hz).1)
    simpa [T, dp] using h1.trans h2
  set TL : Finset (ℕ × ℕ) := T.filter (fun t => t0 ≤ dp t) with hTLdef
  set TS : Finset (ℕ × ℕ) := T.filter (fun t => ¬ t0 ≤ dp t) with hTSdef
  have hsplit : (T.card : ℝ) = (TL.card : ℝ) + (TS.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun t => t0 ≤ dp t)
    show ((T.card : ℕ) : ℝ) = ((TL.card : ℕ) : ℝ) + ((TS.card : ℕ) : ℝ)
    rw [← h, Nat.cast_add]
  -- large part
  have hTL : (TL.card : ℝ) ≤ Vm * t0 ^ (-(19/20 : ℝ)) := by
    have hpos : (0:ℝ) < t0 ^ (19/20 : ℝ) := Real.rpow_pos_of_pos ht0pos _
    have hle1 : ∑ t ∈ TL, (dp t)^(19/20:ℝ) ≤ ∑ t ∈ T, (dp t)^(19/20:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t htT hnot
      exact Real.rpow_nonneg (hdnn t htT) _
    have hle2 : (TL.card : ℝ) * t0 ^ (19/20 : ℝ) ≤ ∑ t ∈ TL, (dp t)^(19/20:ℝ) := by
      have hstep : ∀ t ∈ TL, t0^(19/20:ℝ) ≤ (dp t)^(19/20:ℝ) := by
        intro t ht
        have ht0 : t0 ≤ dp t := (Finset.mem_filter.mp ht).2
        exact Real.rpow_le_rpow ht0pos.le ht0 (by norm_num)
      have := Finset.sum_le_sum hstep
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hle3 : (TL.card : ℝ) * t0^(19/20:ℝ) ≤ Vm := by linarith
    have hdiv := (le_div_iff₀ hpos).mpr hle3
    have heq : Vm / t0^(19/20:ℝ) = Vm * t0^(-(19/20:ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht0pos.le]
    rwa [heq] at hdiv
  have ht0pow : t0 ^ (-(19/20 : ℝ)) = R0 ^ (19/39 : ℝ) := by
    rw [ht0def, ← Real.rpow_mul hR0pos.le]
    norm_num
  have hTL' : (TL.card : ℝ) ≤ Vm * R0 ^ (19/39 : ℝ) := by
    rw [← ht0pow]; exact hTL
  -- small part
  have hTS_feat : ∀ t ∈ TS, t.2 ≤ B ∧ G ≤ Nat.gcd t.1 t.2 ∧
      (G:ℝ) * (Nat.gcd t.1 t.2 : ℝ) ≤ (B:ℝ) * dp t ∧ 0 < dp t ∧ dp t < t0 := by
    intro t ht
    obtain ⟨htT, hnot⟩ := Finset.mem_filter.mp ht
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp htT
    obtain ⟨hcy, hKle, hGg, hGdg⟩ := hS z hzS
    have hlt : dp (z.2, K z) < t0 := lt_of_not_ge hnot
    refine ⟨by simpa using hKle, by simpa [g] using hGg, ?_, ?_, hlt⟩
    · simpa [g, dp, d, D, K] using hGdg
    · have h1 : (0:ℝ) < (G:ℝ) * (Nat.gcd z.2 (K z) : ℝ) := by
        have h2 : (0:ℝ) < (Nat.gcd z.2 (K z) : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le hG hGg : 0 < Nat.gcd z.2 (K z))
        positivity
      have h2 : (G:ℝ) * (Nat.gcd z.2 (K z) : ℝ) ≤ (B:ℝ) * dp (z.2, K z) := by
        simpa [g, dp, d, D, K] using hGdg
      have h3 : (0:ℝ) < (B:ℝ) * dp (z.2, K z) := lt_of_lt_of_le h1 h2
      nlinarith [hBpos]
  have hTSpos : ∀ t ∈ TS, 0 < t.2 := by
    intro t ht
    have hf := hTS_feat t ht
    by_contra hzero
    have hz : t.2 = 0 := by omega
    have hgcd0 : Nat.gcd t.1 t.2 = t.1 := by rw [hz]; simp
    have hGle : G ≤ t.1 := by rw [← hgcd0]; exact hf.2.1
    have hdp : dp t = (t.1 : ℝ) := by simp [dp, hz]
    have hdp_lt1 : dp t < 1 := lt_of_lt_of_le hf.2.2.2.2 ht0le1
    have ht1lt : t.1 < 1 := by
      have : (t.1 : ℝ) < 1 := by rw [← hdp]; exact hdp_lt1
      exact_mod_cast this
    omega
  let fib : ℕ → Finset (ℕ × ℕ) := fun gg => TS.filter (fun t => Nat.gcd t.1 t.2 = gg)
  have hmapsto : Set.MapsTo (fun t : ℕ × ℕ => Nat.gcd t.1 t.2) ↑TS ↑(Finset.Icc G B) := by
    intro t ht
    have hf := hTS_feat t ht
    refine Finset.mem_Icc.mpr ⟨hf.2.1, ?_⟩
    exact le_trans (Nat.gcd_le_right t.1 (hTSpos t ht)) hf.1
  have hcardTS : TS.card = ∑ gg ∈ Finset.Icc G B, (fib gg).card := by
    exact Finset.card_eq_sum_card_fiberwise hmapsto
  set I' : Finset ℕ := (Finset.Icc G B).filter (fun gg => (fib gg).Nonempty) with hI'def
  have hsumI' : ∑ gg ∈ Finset.Icc G B, (fib gg).card = ∑ gg ∈ I', (fib gg).card := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro gg hggI hggI'
    have hnot : ¬ (fib gg).Nonempty := by
      intro hne
      exact hggI' (Finset.mem_filter.mpr ⟨hggI, hne⟩)
    have hempty : fib gg = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    simp [hempty]
  have hI'loc : ∀ gg ∈ I', G ≤ gg ∧ (gg:ℝ) < (B:ℝ) * t0 / (G:ℝ) := by
    intro gg hgg
    obtain ⟨hggI, hne⟩ := Finset.mem_filter.mp hgg
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hggI
    refine ⟨h1, ?_⟩
    obtain ⟨t, ht⟩ := hne
    have htTS : t ∈ TS := (Finset.mem_filter.mp ht).1
    have htfeat := hTS_feat t htTS
    have hgcd : Nat.gcd t.1 t.2 = gg := (Finset.mem_filter.mp ht).2
    have hlt : (B:ℝ) * dp t < (B:ℝ) * t0 := mul_lt_mul_of_pos_left htfeat.2.2.2.2 hBpos
    have hle : (G:ℝ) * (gg:ℝ) ≤ (B:ℝ) * dp t := by
      have := htfeat.2.2.1
      rw [hgcd] at this
      exact this
    rw [lt_div_iff₀ hGpos]
    nlinarith [hle, hlt]
  have hI'card : (I'.card : ℝ) ≤ (B:ℝ) * t0 / (G:ℝ) + 1 := by
    have hsub : I' ⊆ Finset.range (Nat.floor ((B:ℝ) * t0 / (G:ℝ)) + 1) := by
      intro gg hgg
      have h := (hI'loc gg hgg).2
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      exact Nat.le_floor (le_of_lt h)
    have hc : I'.card ≤ Nat.floor ((B:ℝ) * t0 / (G:ℝ)) + 1 := by
      simpa using (Finset.card_le_card hsub)
    have hc' : (I'.card : ℝ) ≤ (Nat.floor ((B:ℝ) * t0 / (G:ℝ)) : ℝ) + 1 := by
      exact_mod_cast hc
    have hfl : (Nat.floor ((B:ℝ) * t0 / (G:ℝ)) : ℝ) ≤ (B:ℝ) * t0 / (G:ℝ) :=
      Nat.floor_le (by positivity)
    linarith
  have hfibcard : ∀ gg ∈ I', ((fib gg).card : ℝ) ≤ 2 + 2 * (B:ℝ) * t0 / (gg:ℝ)^2 := by
    intro gg hgg
    obtain ⟨hggI, hne⟩ := Finset.mem_filter.mp hgg
    have hggG : G ≤ gg := (Finset.mem_Icc.mp hggI).1
    have hggpos : (0:ℝ) < (gg:ℝ) := by exact_mod_cast (lt_of_lt_of_le hG hggG)
    -- reduction map
    set red : ℕ × ℕ → ℕ × ℕ := fun t => (t.1 / gg, t.2 / gg) with hreddef
    set U : Finset (ℕ × ℕ) := (fib gg).image red with hUdef
    have hinjred : Set.InjOn red ↑(fib gg) := by
      intro t ht t' ht' heq
      have hg1 : Nat.gcd t.1 t.2 = gg := (Finset.mem_filter.mp ht).2
      have hg2 : Nat.gcd t'.1 t'.2 = gg := (Finset.mem_filter.mp ht').2
      have hd1 : gg ∣ t.1 := by rw [← hg1]; exact Nat.gcd_dvd_left _ _
      have hd2 : gg ∣ t.2 := by rw [← hg1]; exact Nat.gcd_dvd_right _ _
      have hd1' : gg ∣ t'.1 := by rw [← hg2]; exact Nat.gcd_dvd_left _ _
      have hd2' : gg ∣ t'.2 := by rw [← hg2]; exact Nat.gcd_dvd_right _ _
      have hf1 : t.1 / gg = t'.1 / gg := congrArg Prod.fst heq
      have hf2 : t.2 / gg = t'.2 / gg := congrArg Prod.snd heq
      have e1 : t.1 = gg * (t.1 / gg) := (Nat.mul_div_cancel' hd1).symm
      have e2 : t.2 = gg * (t.2 / gg) := (Nat.mul_div_cancel' hd2).symm
      have e1' : t'.1 = gg * (t'.1 / gg) := (Nat.mul_div_cancel' hd1').symm
      have e2' : t'.2 = gg * (t'.2 / gg) := (Nat.mul_div_cancel' hd2').symm
      have : t = t' := by
        apply Prod.ext
        · rw [e1, e1', hf1]
        · rw [e2, e2', hf2]
      exact this
    have hcardU : (U.card : ℝ) = ((fib gg).card : ℝ) := by
      have := Finset.card_image_of_injOn hinjred
      rw [← this]
    have hUcond : ∀ u ∈ U, 0 < u.2 ∧ (u.2:ℝ) ≤ (B:ℝ)/(gg:ℝ) ∧
        0 < (u.1:ℝ) - a * (u.2:ℝ) ∧ (u.1:ℝ) - a * (u.2:ℝ) ≤ t0/(gg:ℝ) := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      have htTS : t ∈ TS := (Finset.mem_filter.mp ht).1
      have hgcdt : Nat.gcd t.1 t.2 = gg := (Finset.mem_filter.mp ht).2
      have htfeat := hTS_feat t htTS
      have hd1 : gg ∣ t.1 := by rw [← hgcdt]; exact Nat.gcd_dvd_left _ _
      have hd2 : gg ∣ t.2 := by rw [← hgcdt]; exact Nat.gcd_dvd_right _ _
      have hcast1 : ((t.1 / gg : ℕ) : ℝ) = (t.1:ℝ)/(gg:ℝ) :=
        Nat.cast_div hd1 hggpos.ne'
      have hcast2 : ((t.2 / gg : ℕ) : ℝ) = (t.2:ℝ)/(gg:ℝ) :=
        Nat.cast_div hd2 hggpos.ne'
      have ht2pos : 0 < t.2 := hTSpos t htTS
      have hlegg : gg ≤ t.2 := Nat.le_of_dvd ht2pos hd2
      have hcalca : ((t.1:ℝ)/(gg:ℝ)) - a * ((t.2:ℝ)/(gg:ℝ)) = dp t / (gg:ℝ) := by
        simp [dp]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 0 < t.2 / gg
        exact Nat.div_pos hlegg (by omega)
      · rw [hcast2]
        exact div_le_div_of_nonneg_right (by exact_mod_cast htfeat.1) hggpos.le
      · rw [hcast1, hcast2, hcalca]
        exact div_pos htfeat.2.2.2.1 hggpos
      · rw [hcast1, hcast2, hcalca]
        exact div_le_div_of_nonneg_right (le_of_lt htfeat.2.2.2.2) hggpos.le
    have hUdet : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → u.1 * v.2 ≠ v.1 * u.2 := by
      intro u hu v hv hne heq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hv
      have hgcdt : Nat.gcd t.1 t.2 = gg := (Finset.mem_filter.mp ht).2
      have hgcdt' : Nat.gcd t'.1 t'.2 = gg := (Finset.mem_filter.mp ht').2
      have hgg0 : 0 < gg := by omega
      have hcop1 : Nat.Coprime (t.1 / gg) (t.2 / gg) := by
        rw [← hgcdt]
        exact Nat.coprime_div_gcd_div_gcd (by rw [hgcdt]; exact hgg0)
      have hcop2 : Nat.Coprime (t'.1 / gg) (t'.2 / gg) := by
        rw [← hgcdt']
        exact Nat.coprime_div_gcd_div_gcd (by rw [hgcdt']; exact hgg0)
      have hb1 : 0 < t.2 / gg := by
        have hTS1 : t ∈ TS := (Finset.mem_filter.mp ht).1
        have hd2 : gg ∣ t.2 := by rw [← hgcdt]; exact Nat.gcd_dvd_right _ _
        exact Nat.div_pos (Nat.le_of_dvd (hTSpos t hTS1) hd2) hgg0
      have hb2 : 0 < t'.2 / gg := by
        have hTS2 : t' ∈ TS := (Finset.mem_filter.mp ht').1
        have hd2 : gg ∣ t'.2 := by rw [← hgcdt']; exact Nat.gcd_dvd_right _ _
        exact Nat.div_pos (Nat.le_of_dvd (hTSpos t' hTS2) hd2) hgg0
      have hdet := coprime_det_eq hb2 hcop1 hcop2 heq
      exact hne (Prod.ext hdet.1 hdet.2)
    have hwedge := ridge_wedge a ((B:ℝ)/(gg:ℝ)) (t0/(gg:ℝ)) (by positivity) (by positivity) U hUcond hUdet
    have hwedge' : ((fib gg).card : ℝ) ≤ 2 + 2 * ((B:ℝ)/(gg:ℝ)) * (t0/(gg:ℝ)) := by
      rw [← hcardU]
      exact hwedge
    have hcalc : 2 * ((B:ℝ)/(gg:ℝ)) * (t0/(gg:ℝ)) = 2*(B:ℝ)*t0/(gg:ℝ)^2 := by
      field_simp
    linarith
  have hTSle : (TS.card : ℝ) ≤ 6 * ((B:ℝ) * t0 / (G:ℝ)) + 2 := by
    rw [hcardTS, hsumI']
    push_cast
    have hstep1 : ∑ gg ∈ I', ((fib gg).card : ℝ) ≤
        ∑ gg ∈ I', (2 + 2 * (B:ℝ) * t0 / (gg:ℝ)^2) :=
      Finset.sum_le_sum (fun gg hgg => hfibcard gg hgg)
    calc ∑ gg ∈ I', ((fib gg).card : ℝ)
        ≤ ∑ gg ∈ I', (2 + 2 * (B:ℝ) * t0 / (gg:ℝ)^2) := hstep1
      _ = 2 * (I'.card : ℝ) + 2 * (B:ℝ) * t0 * ∑ gg ∈ I', 1/(gg:ℝ)^2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [show ∑ gg ∈ I', 2 * (B:ℝ) * t0 / (gg:ℝ)^2 = 2 * (B:ℝ) * t0 * ∑ gg ∈ I', 1/(gg:ℝ)^2 by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro gg hgg; ring]
          ring
      _ ≤ 2 * ((B:ℝ) * t0 / (G:ℝ) + 1) + 2 * (B:ℝ) * t0 * (2/(G:ℝ)) := by
          have h1 : 2 * (I'.card : ℝ) ≤ 2 * ((B:ℝ) * t0 / (G:ℝ) + 1) := by linarith
          have h2 : ∑ gg ∈ I', 1/(gg:ℝ)^2 ≤ 2/(G:ℝ) := by
            have hsub : ∑ gg ∈ I', 1/(gg:ℝ)^2 ≤ ∑ gg ∈ Finset.Icc G B, 1/(gg:ℝ)^2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro gg hggI hnot
              exact by positivity
            exact hsub.trans (sum_Icc_inv_sq_le G B hG hGB)
          have h3 : 2 * (B:ℝ) * t0 * ∑ gg ∈ I', 1/(gg:ℝ)^2 ≤ 2 * (B:ℝ) * t0 * (2/(G:ℝ)) := by
            apply mul_le_mul_of_nonneg_left h2
            positivity
          linarith
      _ = 6 * ((B:ℝ) * t0 / (G:ℝ)) + 2 := by ring
  -- final assembly
  have hR0t0 : R0 * t0 = R0 ^ (19/39 : ℝ) := by
    rw [ht0def]
    have h := Real.rpow_add hR0pos (1:ℝ) (-(20/39:ℝ))
    rw [show (1:ℝ) + (-(20/39:ℝ)) = 19/39 by norm_num, Real.rpow_one] at h
    rw [h]
  have hBR0 : (B:ℝ) * t0 / (G:ℝ) = R0 ^ (19/39 : ℝ) := by
    have h1 : (B:ℝ) * t0 / (G:ℝ) = R0 * t0 := by
      rw [hR0def]; field_simp
    rw [h1, hR0t0]
  have hRge1 : (1:ℝ) ≤ R0 ^ (19/39 : ℝ) := Real.one_le_rpow hR0ge1 (by norm_num)
  have hgoal : (T.card : ℝ) ≤ (Vm + 8) * R0 ^ (19/39 : ℝ) := by
    have h := hsplit
    have h1 := hTL'
    have h2 := hTSle
    rw [hBR0] at h2
    have h3 : (2:ℝ) ≤ 2 * R0 ^ (19/39 : ℝ) := by linarith
    nlinarith
  simpa [T, R0] using hgoal

end RidgeClocksAux

theorem Conjectures.Collatz.RidgeClocks : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); ∃ V : ℝ, 0 < V ∧ ∀ B G : ℕ, 0 < G → G ≤ B → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z ∧ K z ≤ B ∧ G ≤ g z ∧ (G : ℝ) * (g z : ℝ) ≤ (B : ℝ) * d z) → ((S.image (fun z => (z.2, K z))).card : ℝ) ≤ V * ((B : ℝ) / (G : ℝ)) ^ (19 / 39 : ℝ))) := by
  classical
  exact RidgeClocksAux.ridge_main

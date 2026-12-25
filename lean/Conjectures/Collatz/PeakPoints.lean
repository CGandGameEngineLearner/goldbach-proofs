import Mathlib

open Finset

namespace Itinerary

/-- A length-n residue word in an affine process with unit slopes
determines the initial state modulo the nth power of the base.
The transition rules may change with time. -/
theorem recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a i r))
    (step : ∀ i x, d * U (i+1) x =
      a i (U i x % d) * U i x + b i (U i x % d))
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

def code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x % 2 = 1)

theorem binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x % 2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : code U n x = code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z % 2 = 0 then 1 else 3) * U i z + U i z % 2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x % 2 = U i y % 2 := by
    have e : i ∈ code U n x ↔ i ∈ code U n y := by rw [eq]
    simp only [code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h

end Itinerary

open Real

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

private lemma tailBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ t : ℕ, (((Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (W t x))).card : ℝ) ≤ 4 * r ^ t)) := by
  intro T U O W
  refine ⟨(1 + √3) / √2,radicalRate.1,radicalRate.2,?_⟩
  intro t
  let S := (Icc 1 (2^t)).filter (fun x : ℕ => 2^t < 4*3^(W t x))
  have inj : Set.InjOn (O t) S := by
    intro x hx y hy he
    have h := Itinerary.binary U (fun _ => rfl) (fun _ _ => rfl) t (x := x) (y := y) he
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

open Finset

/-- Two-sided growth with rounded odd steps.  The correction in the
upper estimate is at most half the multiplicative growth minus one half. -/
private lemma trajectoryBounds (T : ℕ → ℕ) (U : ℕ → ℕ → ℕ)
    (branch : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (start : ∀ x, U 0 x = x) (step : ∀ j x, U (j+1) x = T (U j x))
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
    · have e : 2 * T (U n x) = 3*U n x+1 := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card+1 := by
        rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem mem]
      dsimp only
      rw [f,pow_succ,pow_succ,step]
      change m*3*x ≤ _ ∧ _ ≤ m*3*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e,Nat.zero_le (2^n)]
    · have e : 2 * T (U n x) = U n x := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card := by
        rw [range_add_one,filter_insert,ite_eq_right h]
      dsimp only
      rw [f,pow_succ,step]
      change m*x ≤ _ ∧ _ ≤ m*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e]

theorem Conjectures.Collatz.PeakPoints : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let per : ℕ → Prop := fun x => ∃ k : ℕ, k > 0 ∧ Tn k x = x; ∃ r c : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < c ∧ ∀ t : ℕ, ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ per x) → (s.card : ℝ) ≤ c * r ^ t)) := by
  intro T U per
  obtain ⟨r, hr, rate, tail⟩ := tailBound
  let c := 4*r/(r-1)
  have rp : 0 < r := by linarith
  have cp : 0 < c := div_pos (by positivity) (by linarith)
  have eq : c*(r-1) = 4*r := div_mul_cancel₀ _ (by linarith)
  have it (k x) : U k x = T^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change T (U k x) = _
      rw [ih, Function.iterate_succ_apply']
  have perm (k) : Set.BijOn (U k) {x | per x} {x | per x} := by
    have e : {x | per x} = Function.periodicPts T := by
      ext x
      simp only [Set.mem_ofPred_eq,per,it,Function.mem_periodicPts,Function.IsPeriodicPt,
        Function.IsFixedPt]
    rw [e,show U k = T^[k] from funext (it k)]
    exact (Function.bijOn_periodicPts T).iterate k
  have pos (k x) (hp : 0 < x) : 0 < U k x := by
    induction k with
    | zero => exact hp
    | succ k ih =>
      change 0 < (if U k x % 2 = 0 then U k x / 2 else (3*U k x + 1)/2)
      split <;> omega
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
    let W x := ((range t).filter fun i => U i x % 2 = 1).card
    let bad x := 2^t < 4*3^(W x)
    let good := s.filter fun x => ¬ bad x
    have a : ((s.filter bad).card : ℝ) ≤ 4*r^t := by
      apply le_trans _ (tail t)
      norm_cast
      apply card_le_card
      intro x hx
      obtain ⟨h,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs x h).1,(hs x h).2.1⟩,hb⟩
    have b : (good.card : ℝ) ≤ c*r^n := by
      have hp : (good : Set ℕ) ⊆ {x | per x} := fun x h => (hs x (mem_filter.mp h).1).2.2
      rw [← card_image_iff.mpr ((perm t).injOn.mono hp)]
      apply ih
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx',lo⟩ := mem_filter.mp hx
      obtain ⟨p,u,q⟩ := hs x hx'
      refine ⟨pos t x p,?_,(perm t).mapsTo q⟩
      have tr : 2^t*(2*U t x+1) ≤ 3^(W x)*(2*x+2^t) :=
        (trajectoryBounds T U (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) t x).2
      have ub : 4 * 3^(W x) ≤ 2^t := Nat.le_of_not_gt lo
      have e : 2^t*(2*U t x+1) ≤ 2^t*2^t := calc
        _ ≤ _ := tr
        _ ≤ 3^(W x)*(4*2^t) := Nat.mul_le_mul_left _ (by change x ≤ 2^t at u; omega)
        _ = 4*3^(W x)*2^t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ub
      have v := Nat.le_of_mul_le_mul_left e (by positivity)
      rw [show 2^t = 2^n * 2 from pow_succ 2 n] at v
      omega
    rw [← card_filter_add_card_filter_not (s := s) bad, Nat.cast_add]
    apply le_trans (add_le_add a b)
    unfold t
    rw [pow_succ]
    nlinarith only [congrArg (· * r^n) eq]

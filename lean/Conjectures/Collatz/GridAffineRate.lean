import Mathlib
import Conjectures.Collatz.GridLabelChanges
import Conjectures.Collatz.GridRemoveLogWeight
import Conjectures.Collatz.GridRotationModulus
import Conjectures.Collatz.GridLogVariation

open Finset Filter Real

namespace DyadicApprox

/-- Transfer interval estimates and adjacent mean differences to one
affine approximation on every initial interval. The reference slope is set last. -/
private lemma patch {X : ℕ} (hx : 0 < X) (S F μ : ℕ → ℝ) (r K : ℝ)
    (rk : 0 ≤ r) (small : r ≤ √(X:ℝ)) (pk : 0 ≤ K)
    (bounded : ∀ y, 0 ≤ S y ∧ S y ≤ y)
    (mean : ∀ u, 0 < u → 0 ≤ μ u ∧ μ u ≤ 1)
    (shift : ∀ y, |F y - S y| ≤ 1)
    (nearby : ∀ u : ℕ, √(X:ℝ) ≤ u →
      (∀ y : ℕ, u ≤ y → y ≤ 2*u → |S y - S u - ((y:ℝ)-u)*μ u| * r ≤ K*u) ∧
      |μ (2*u) - μ u| * r ≤ K) :
    ∀ y : ℕ, y ≤ 2*X → |F y - F (2*X) / (2*X) * y| * r ≤ (10+16*K)*X := by
  have root := Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)
  have rough (u : ℕ) (hu : 0 < u) (h : (u:ℝ) ≤ 2*√(X:ℝ)) (y : ℕ) (le : y ≤ 2*u) :
      |S y - (y:ℝ)*μ u| * r ≤ 4*X + 4*K*u := by
    obtain ⟨a,b⟩ := mean u hu
    have lo := mul_nonneg (by positivity : (0:ℝ) ≤ y) a
    have hi := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ y) b
    have t : |S y - (y:ℝ)*μ u| ≤ 4*√(X:ℝ) :=
      abs_le.mpr (by constructor <;> linarith [(bounded y).1,(bounded y).2,
        show (y:ℝ) ≤ 2*u by exact_mod_cast le])
    apply (mul_le_mul t small rk (by positivity)).trans
    nlinarith [mul_nonneg pk (Nat.cast_nonneg (α:=ℝ) u)]
  have mesh (k y : ℕ) (le : y ≤ 2 * 2^k) :
      |S y - y * μ (2^k)| * r ≤ 4*X + 4*K*(2^k) := by
    induction k generalizing y with
    | zero =>
      have a : (1:ℝ) ≤ √(X:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hx)
      simpa using rough 1 one_pos (by push_cast;linarith) y (by simpa using le)
    | succ k ih =>
      let u : ℕ := 2^k
      rw [pow_succ',pow_succ']
      rw [pow_succ'] at le
      change |S y - y * μ (2*u)| * r ≤ 4*X + 4*K*(2*((2:ℝ)^k))
      change y ≤ 2*(2*u) at le
      have hcast : (u:ℝ) = 2^k := by simp [u]
      have up : 0 < u := by unfold u;positivity
      by_cases b : (u:ℝ) < √(X:ℝ)
      · simpa only [Nat.cast_mul,Nat.cast_ofNat,hcast] using
          rough (2*u) (by omega) (by push_cast;linarith) y le
      have big := le_of_not_gt b
      have drift := (nearby u big).2
      have localBound := (nearby (2*u) (by push_cast;linarith)).1
      have approx (z : ℕ) (hz : z ≤ 2*u) :
          |S z - z * μ (2*u)| * r ≤ 4*X+6*K*u := by
        have v := ih z hz
        rw [← hcast] at v
        have t := mul_le_mul_of_nonneg_left drift (Nat.cast_nonneg (α:=ℝ) z)
        have w := abs_sub_le (S z) (z * μ u) (z * μ (2*u))
        rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) z),abs_sub_comm (μ u)] at w
        have e := mul_le_mul_of_nonneg_right (show (z:ℝ) ≤ 2*u by exact_mod_cast hz) pk
        linarith only [v,t,e,mul_le_mul_of_nonneg_right w rk]
      rw [← hcast]
      rcases le_total y (2*u) with h|h
      · linarith only [approx y h,mul_nonneg pk (Nat.cast_nonneg (α:=ℝ) u)]
      have a := localBound y h le
      have v := approx (2*u) le_rfl
      have w := abs_sub_le (S y - y*μ (2*u)) (S (2*u) - ((2*u:ℕ):ℝ)*μ (2*u)) 0
      rw [sub_zero,sub_zero,sub_sub_sub_comm,← sub_mul] at w
      push_cast at w a v
      linarith only [a,v,mul_le_mul_of_nonneg_right w rk]
  let k := Nat.log 2 X + 1
  have a : X ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have b : (2:ℝ)^k ≤ 2*X := by
    exact_mod_cast (show 2^k ≤ 2*X by unfold k; rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hx.ne'))
  have rh : r ≤ (X:ℝ) := small.trans (by nlinarith [show (1:ℝ) ≤ X by exact_mod_cast hx])
  have fitted (y : ℕ) (hy : y ≤ 2*X) : |F y - y * μ (2^k)| * r ≤ (5+8*K)*X := by
    have w := mul_le_mul_of_nonneg_right (abs_sub_le (F y) (S y) (y * μ (2^k))) rk
    linarith only [w,mesh k y (by omega),mul_le_mul_of_nonneg_right (shift y) rk,
      rh,mul_le_mul_of_nonneg_left b pk]
  intro y hy
  let q := F (2*X)/(2*(X:ℝ))
  have e : F (2*X) - ((2*X:ℕ):ℝ) * μ (2^k) = (q-μ (2^k))*(2*(X:ℝ)) := by
    unfold q
    push_cast
    field_simp
  have v := fitted (2*X) le_rfl
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 2*(X:ℝ))] at v
  have t := abs_sub_le (F y) (y*μ (2^k)) (q*y)
  rw [mul_comm (y:ℝ),← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) y),
    abs_sub_comm (μ _),mul_comm (μ _)] at t
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (y:ℝ) ≤ 2*X by exact_mod_cast hy) (abs_nonneg (q-μ (2^k)))) rk
  change |F y - q*y| * r ≤ _
  linarith only [v,fitted y hy,g,mul_le_mul_of_nonneg_right t rk]


private lemma normalization (f : ℕ → ℝ) (h : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (u : ℕ) (hu : 0 < u) :
    let b := fun n : ℕ => Real.log ((n:ℝ)/u)/Real.log 2
    let G := fun x : ℝ => ∑ n ∈ Ico u (2*u), f n * (min x (b (n+1)) - min x (b n))
    (0 ≤ G 1 ∧ G 1 ≤ 1) ∧ G 0 = 0 := by
  intro b G
  have mono (n m : ℕ) (a : u ≤ n) (e : n ≤ m) : b n ≤ b m := by
    have : 0 < n := hu.trans_le a
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by gcongr))
      (Real.log_nonneg (by norm_num))
  have zero : b u = 0 := by simp [b,div_self (by positivity : (u:ℝ) ≠ 0)]
  have pos (n : ℕ) (hn : u ≤ n) : 0 ≤ b n := zero.symm.le.trans (mono u n le_rfl hn)
  let w := fun n => min 1 (b n)
  have nn (n : ℕ) (hn : n ∈ Ico u (2*u)) : 0 ≤ w (n+1) - w n :=
    sub_nonneg.mpr (min_le_min le_rfl (mono n (n+1) (mem_Ico.mp hn).1 (by omega)))
  refine ⟨⟨sum_nonneg fun i hi => mul_nonneg (h i).1 (nn i hi),?_⟩,?_⟩
  · calc G 1
      _ ≤ ∑ n ∈ Ico u (2*u), (w (n+1)-w n) :=
        sum_le_sum fun i hi => mul_le_of_le_one_left (nn i hi) (h i).2
      _ ≤ 1 := by rw [sum_Ico_sub w (by omega)]; simp [w,zero]
  · apply sum_eq_zero
    intro n hn
    have a := (mem_Ico.mp hn).1
    rw [min_eq_left (pos n a),min_eq_left (pos (n+1) (by omega)),sub_self,mul_zero]

/-- Compare the variation on any shell above the square-root cutoff with
one common budget. This removes the dependence on the target from the rate. -/
private lemma budget {X t : ℕ} (xp : 0 < X) (tp : 0 < t) (z D : ℝ) (pd : 0 < D)
    (hz : z = log X) (lo : 1 ≤ z) (ht : 4*log t ≤ z) (hsize : (12*D)^2 ≤ z)
    (V : ℕ → ℕ)
    (cost : ∀ u : ℕ, t < u → ((V u:ℝ)+1)*√(log ((u:ℝ)/t)) ≤ D*u) :
    let r := z^(1/9 : ℝ)
    let d := 12*D/√z
    (0 ≤ r ∧ r ≤ √(X:ℝ)) ∧ (0 < d ∧ d ≤ 1) ∧
      d*r ≤ 12*D ∧ d^(2/9 : ℝ)*r = (12*D)^(2/9 : ℝ) ∧
      ∀ u : ℕ, √(X:ℝ) ≤ u → t < u ∧ 6*(V u:ℝ)/u ≤ d := by
  intro r d
  have p : 0 < z := by linarith
  have small : r ≤ √z := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le lo (by norm_num)
  refine ⟨⟨by unfold r; positivity,small.trans (Real.sqrt_le_sqrt
    (by rw [hz]; linarith [Real.log_le_sub_one_of_pos (show 0 < (X:ℝ) by positivity)]))⟩,
    ⟨by unfold d; positivity, (div_le_one (by positivity)).mpr
      (Real.le_sqrt_of_sq_le hsize)⟩,?_,?_,?_⟩
  · have a := mul_le_mul_of_nonneg_left small (by unfold d; positivity : 0 ≤ d)
    rwa [show d * √z = 12 * D from div_mul_cancel₀ _ (by positivity)] at a
  · unfold d r
    rw [Real.div_rpow (by positivity) (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul p.le,
      show (1:ℝ)/2 * (2/9) = 1/9 by norm_num,div_mul_cancel₀ _ (by positivity)]
  · intro u hu
    have up : 0 < (u:ℝ) := lt_of_lt_of_le (by positivity) hu
    have l := Real.log_le_log (by positivity) hu
    rw [Real.log_sqrt (by positivity),← hz] at l
    have tu : t < u := by
      exact_mod_cast (Real.log_lt_log_iff (by positivity : 0 < (t:ℝ)) up).mp (by linarith)
    have m : z ≤ 4*log ((u:ℝ)/t) := by rw [Real.log_div up.ne' (by positivity)]; linarith
    have e : √z ≤ 2*√(log ((u:ℝ)/t)) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ log ((u:ℝ)/t) by linarith)]
    refine ⟨tu,(div_le_div_iff₀ up (by positivity)).mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (V u)),
      cost u tu,Real.sqrt_nonneg (log ((u:ℝ)/t))]

end DyadicApprox

theorem Conjectures.Collatz.GridAffineRate : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h n => ∑ i ∈ Finset.range h, (Tn i n % 2); let E : ℕ → ℕ → ℕ → Prop := fun h l n => ∀ i : ℕ, i < l → Tn h (n + i) = Tn h n; let S : ℕ → ℕ → ℕ → Prop := fun h l n => E h l n ∧ ∀ i : ℕ, i < l → q h (n + i) = q h n; let B : ℕ → ℕ → ℕ := fun h l => cnt (2 ^ h) (fun n => ¬ S h l n); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let Sep : ℝ → Prop := fun a => ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ |(q : ℝ) * a - p| * Real.rpow q (9 / 2); let a : ℝ := Real.log 3 / Real.log 2; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); (∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → (B h 2 : ℝ) * Real.sqrt h ≤ C * (2 : ℝ) ^ h) → Sep a → ∃ D : ℝ, 0 < D ∧ ∀ t : ℕ, 0 < t → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ ∀ y : ℕ, y ≤ 2 * X → |F t y - F t (2 * X) / (2 * (X : ℝ)) * y| * Real.rpow (Real.log X) (1 / 9) ≤ D * X)) := by
  classical
  intro T Tn cnt q E S B R Sep a F hB sep
  let f : ℕ → ℕ → ℝ := fun t n => if R n t then 1 else 0
  let V : ℕ → ℕ → ℕ := fun t U => cnt (5*U) (fun i => f t (U+i+1) ≠ f t (U+i))
  let b := fun U n : ℕ => Real.log ((n:ℝ)/U)/Real.log 2
  let G := fun (t U : ℕ) (x : ℝ) =>
    ∑ n ∈ Ico U (2*U), f t n * (min x (b U (n+1)) - min x (b U n))
  let H := fun (t U : ℕ) (x : ℝ) => G t U (Int.fract x) - Int.fract x * G t U 1
  obtain ⟨D,pd,cost⟩ := Conjectures.Collatz.GridLabelChanges hB
  obtain ⟨C,pc,modulus⟩ := Conjectures.Collatz.GridRotationModulus a sep
  let W := C * (12*D)^(2/9 : ℝ)
  let K := 4*W+12*D
  have pw : 0 < W := by unfold W; positivity
  have pk : 0 < K := by unfold K; positivity
  refine ⟨10+16*K,by positivity,?_⟩
  intro t tp
  let P := fun y : ℕ => ∑ i ∈ range y, f t i
  let μ := fun u : ℕ => G t u 1
  have unit (i : ℕ) : 0 ≤ f t i ∧ f t i ≤ 1 := by unfold f; split <;> simp
  have cap (y : ℕ) : 0 ≤ P y ∧ P y ≤ y := by
    refine ⟨sum_nonneg fun i _ => (unit i).1,?_⟩
    calc P y
      _ ≤ ∑ _i ∈ range y, (1:ℝ) := sum_le_sum fun i _ => (unit i).2
      _ = y := by simp
  have shift (y : ℕ) : |F t y - P y| ≤ 1 := by
    have a1 : F t y = ∑ n ∈ range y, f t (n+1) :=
      (sum_boole (R:=ℝ) (fun n => R (n+1) t) (range y)).symm
    have h := sum_range_succ' (f t) y
    rw [sum_range_succ,← a1] at h
    unfold P
    exact abs_le.mpr (by constructor <;> linarith [(unit 0).1,(unit 0).2,(unit y).1,(unit y).2])
  have gl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop (0:ℕ),gl.eventually (eventually_ge_atTop 1),
    gl.eventually (eventually_ge_atTop (4*log t)),
    gl.eventually (eventually_ge_atTop ((12*D)^2))] with X xp lo ht size
  let z := Real.log X
  let r := z^(1/9 : ℝ)
  let d := 12*D/√z
  obtain ⟨⟨pr,small⟩,⟨dp,d1⟩,dr,law,bd⟩ := DyadicApprox.budget xp tp z D pd rfl lo ht size
    (V t) (fun u hu => cost t u tp hu)
  refine ⟨xp,DyadicApprox.patch xp P (F t) μ r K pr small pk.le cap
    (fun u hu => (DyadicApprox.normalization (f t) unit u hu).1) shift ?_⟩
  intro u hu
  obtain ⟨tu,v⟩ := bd u hu
  have up := tp.trans tu
  obtain ⟨reg,bv,drift⟩ := Conjectures.Collatz.GridLogVariation t u tp tu
  change |μ (2*u)-μ u| ≤ 2*(V t u:ℝ)/u at drift
  have osc := modulus (H t u) reg d dp d1 (fun m x a b => (bv m x a b).trans v)
  have h0 : H t u 0 = 0 := by
    have g : G t u 0 = 0 := (DyadicApprox.normalization (f t) unit u up).2
    simp [H,g]
  have bound (x : ℝ) : |H t u x| ≤ C*d^(2/9:ℝ) := by simpa [h0] using osc x 0
  constructor
  · intro y low high
    have ls := Conjectures.Collatz.GridRemoveLogWeight t u up (C*d^(2/9:ℝ))
      (by unfold d; positivity) bound y low high
    rw [sum_Ico_eq_sub _ low] at ls
    apply (mul_le_mul_of_nonneg_right ls pr).trans
    calc
      _ = 4*W*u := by
        unfold W
        rw [← law]
        ring
      _ ≤ K*u := mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)
  · have sm : 2*(V t u:ℝ)/u ≤ 6*(V t u:ℝ)/u :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (V t u)]) (by positivity)
    exact (mul_le_mul_of_nonneg_right (drift.trans (sm.trans v)) pr).trans
      (dr.trans (by unfold K; linarith))

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private noncomputable def inc (z : ℕ) : ℝ := Real.log ((3 * (z : ℝ) + 1) / (3 * (z : ℝ)))

private theorem correction (S : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
    (hs : ∀ z ∈ S, m ≤ z ∧ z % 2 = 1) :
    (∑ z ∈ S, (1 / (3 * (z : ℝ)) - inc z)) ≤ 1 / (8 * (m : ℝ)) := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => rw [sum_empty]; positivity
  | insert a S lt ih =>
    obtain ⟨ma, odd⟩ := hs a (mem_insert_self _ _)
    have tail := ih (a+2) (by omega) (by
      intro z hz
      have hz' := hs z (mem_insert_of_mem hz)
      have := lt z hz
      omega)
    push_cast at tail
    have ap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have lo : 1 / (3 * (a : ℝ) + 1) ≤ inc a := by
      unfold inc
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
    have diff : 1 / (3 * (a : ℝ)) - 1 / (3 * (a : ℝ) + 1) ≤
        1 / (8 * (a : ℝ)) - 1 / (8 * ((a : ℝ)+2)) := by
      field_simp
      linarith only [show (3 : ℝ) ≤ a by exact_mod_cast (show 3 ≤ a by omega)]
    have mono : 1 / (8 * (a : ℝ)) ≤ 1 / (8 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [sum_insert (fun ha => (lt_irrefl a) (lt a ha))]
    linarith only [lo, diff, tail, mono]

private theorem floor_bound (z k h b : ℕ) (hz : 0 < z) (hk : 0 < k)
    (hh : 0 < h) (hb : 0 < b) :
    let v := (8*k*h)/(3*b*z)
    let u := (b : ℝ) / (8 * (k : ℝ) * (h : ℝ))
    u * (v : ℝ) ≤ 1 / (3 * (z : ℝ)) ∧ inc z ≤ u * (v : ℝ) + u := by
  intro v u
  have left : (v : ℝ) * (3 * (b : ℝ) * z) ≤ 8 * (k : ℝ) * h := by
    exact_mod_cast Nat.div_mul_le_self (8*k*h) (3*b*z)
  have right : 8 * (k : ℝ) * h < (v : ℝ) * (3 * (b : ℝ) * z) + 3 * (b : ℝ) * z := by
    exact_mod_cast (Nat.lt_div_mul_add (a := 8*k*h) (b := 3*b*z) (by positivity))
  constructor
  · unfold u
    field_simp
    linarith only [left]
  · unfold inc u
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    field_simp
    linarith only [right]

private theorem log_step (u v : ℕ) (hu : 0 < u)
    (hv : v = if u % 2 = 0 then u / 2 else (3 * u + 1) / 2) :
    Real.log (v : ℝ) - Real.log (u : ℝ) + Real.log 2 =
      if u % 2 = 1 then Real.log 3 + inc u else 0 := by
  have h : (0 : ℝ) < u := by exact_mod_cast hu
  by_cases he : u % 2 = 0
  · rw [ite_eq_left he] at hv
    rw [ite_eq_right (show u % 2 ≠ 1 by omega)]
    have eq : (v : ℝ) = (u : ℝ) / 2 := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (show v * 2 = u by omega)
    rw [eq, Real.log_div (by positivity) (by norm_num)]
    ring
  · rw [ite_eq_right he] at hv
    rw [ite_eq_left (show u % 2 = 1 by omega)]
    have eq : (v : ℝ) = (3 * (u : ℝ) + 1) / 2 := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (show v * 2 = 3 * u + 1 by omega)
    unfold inc
    rw [eq, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring

private theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  rw [← Real.log_div hb.ne' ha.ne']
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, sub_div, div_self hb.ne']

private theorem far_double (u v h b : ℕ) (hh : 0 < h)
    (hu : h < u) (hu' : u < 2*h) (hv : 0 < v) (hv' : v < 2*h)
    (bh : b ≤ h) (side : 1 < b → 2*u < 3*h → 2*v < 3*h) :
    (b : ℝ) / (4 * (h : ℝ)) < Real.log 2 + Real.log (u : ℝ) - Real.log (v : ℝ) := by
  have up : 0 < u := by omega
  rw [← Real.log_mul (by norm_num) (by positivity)]
  refine lt_of_lt_of_le ?_ (log_gap (by positivity) (by positivity))
  rcases le_or_gt b 1 with small|big
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (b : ℝ) ≤ 1 := by exact_mod_cast small
    have h2 : (v : ℝ) + 1 ≤ 2 * u := by exact_mod_cast (show v+1 ≤ 2*u by omega)
    have h3 : (u : ℝ) < 2 * h := by exact_mod_cast hu'
    nlinarith only [h3, mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*(u : ℝ) by positivity),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4*(h : ℝ) by positivity)]
  · apply lt_of_le_of_lt (b := (1:ℝ)/4)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [show (b : ℝ) ≤ h by exact_mod_cast bh]
    · have hn : 2*v < 3*u := by have := side big; omega
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith only [show 2*(v : ℝ) < 3*u by exact_mod_cast hn]

private theorem far_same (u v h b : ℕ) (hh : 0 < h) (hu : 0 < u)
    (hv : v < 2*h) (hb : 0 < b) (uv : u < v) (eq : u % b = v % b) :
    (b : ℝ) / (4 * (h : ℝ)) < Real.log (v : ℝ) - Real.log (u : ℝ) := by
  have vp := hu.trans uv
  have d : u + b ≤ v := by
    have hd : (b : ℤ) ∣ (v : ℤ) - u := Nat.ModEq.dvd eq
    have hl := Int.le_of_dvd (show 0 < (v : ℤ) - u by omega) hd
    omega
  refine lt_of_lt_of_le ?_ (log_gap (by positivity) (by positivity))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (u : ℝ) + b ≤ v := by exact_mod_cast d
  have h2 : (v : ℝ) < 4*h := by exact_mod_cast (show v < 4*h by omega)
  linarith only [mul_lt_mul_of_pos_left h2 (show 0 < (b : ℝ) by positivity),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4*(h : ℝ) by positivity)]

theorem Conjectures.Collatz.BridgeArcDecoder : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); ∀ h x n b : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → 0 < b → b ≤ h → ∀ y A : ℕ, h < y → y < 2 * h → y % 2 = 1 → y % b = x % b → (1 < b → (2 * y < 3 * h ↔ 2 * x < 3 * h)) → (|F h x n b - (A : ℝ) * Real.log 2 - Real.log ((3 * (h : ℝ) + 1) / (2 * (y : ℝ)))| ≤ (b : ℝ) / (8 * (h : ℝ)) ↔ (y = x ∧ A = n + 1)))) := by
  classical
  intro T X Arc O F
  have estimate (h x n b : ℕ) (hh : 3 ≤ h) (hm : h % 4 = 3)
      (arc : Arc h x n) (hb : 0 < b) :
      |F h x n b - ((n+1 : ℕ) : ℝ) * Real.log 2 -
        (Real.log (3 * (h : ℝ) + 1) - Real.log 2 - Real.log (x : ℝ))| ≤
        (b : ℝ) / (8 * (h : ℝ)) := by
    obtain ⟨hx, _, _, _, endx, first⟩ := arc
    have hh' : 0 < h := by omega
    have ge (i : ℕ) (hi : i ≤ n) : h ≤ X i x := by
      rcases hi.eq_or_lt with rfl | hi
      · exact endx.ge
      · exact (first i hi).le
    have mem (i : ℕ) (hi : i ∈ O x n) : i ≤ n ∧ X i x % 2 = 1 := by
      simpa [O, Nat.lt_succ_iff] using hi
    have unique (i j : ℕ) (ij : i < j) (jn : j ≤ n) (eq : X i x = X j x) : False := by
      have shift (d : ℕ) : X (i+d) x = X (j+d) x := by
        induction d with
        | zero => exact eq
        | succ d ih => exact congrArg T ih
      have eq' := shift (n-j)
      rw [show j+(n-j) = n by omega, endx] at eq'
      exact (first (i+(n-j)) (by omega)).ne eq'.symm
    have inj : Set.InjOn (fun i => X i x) ↑(O x n) := by
      intro i hi j hj eq
      rcases lt_trichotomy i j with hlt|heq|hgt
      · exact (unique i j hlt (mem j hj).1 eq).elim
      · exact heq
      · exact (unique j i hgt (mem i hi).1 eq.symm).elim
    have corr := correction ((O x n).image (fun i => X i x)) h hh (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact ⟨ge i (mem i hi).1, (mem i hi).2⟩)
    rw [sum_image inj, sum_sub_distrib] at corr
    have logId :
        (∑ i ∈ range (n+1), (Real.log (X (i+1) x : ℝ) - Real.log (X i x : ℝ) + Real.log 2)) =
        ∑ i ∈ O x n, (Real.log 3 + inc (X i x)) := by
      unfold O
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      have hi' := ge i (Nat.le_of_lt_succ (mem_range.mp hi))
      exact log_step _ _ (by omega) rfl
    rw [sum_add_distrib, sum_range_sub (fun i => Real.log (X i x : ℝ)),
        sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at logId
    have endl : Real.log (X (n+1) x : ℝ) = Real.log (3 * (h : ℝ) + 1) - Real.log 2 := by
      have last : X (n+1) x = T h := congrArg T endx
      have eq : (X (n+1) x : ℝ) = (3 * (h : ℝ) + 1) / 2 := by
        rw [last, eq_div_iff (by norm_num)]
        exact_mod_cast (show T h * 2 = 3 * h + 1 by unfold T; split <;> omega)
      rw [eq, Real.log_div (by positivity) (by norm_num)]
    rw [endl, show X 0 x = x by rfl] at logId
    let k := (O x n).card
    let v (i : ℕ) := (8*k*h)/(3*b*X i x)
    let u := (b : ℝ) / (8 * (k : ℝ) * (h : ℝ))
    have hk : 0 < k := card_pos.mpr ⟨n, by
      simp only [O, mem_filter, mem_range, endx]
      omega⟩
    have per (i : ℕ) (hi : i ∈ O x n) :
        u * (v i : ℝ) ≤ 1 / (3 * (X i x : ℝ)) ∧ inc (X i x) ≤ u * (v i : ℝ) + u :=
      floor_bound _ _ _ _ (hh'.trans_le (ge i (mem i hi).1)) hk hh' hb
    have lower := sum_le_sum (s := O x n) (fun i hi => (per i hi).1)
    have upper := sum_le_sum (s := O x n) (fun i hi => (per i hi).2)
    have uf : ((O x n).card : ℝ) * u = (b : ℝ) / (8 * (h : ℝ)) := by
      change (k : ℝ) * u = _
      unfold u
      field_simp
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, uf] at upper
    have form : F h x n b = ((O x n).card : ℝ) * Real.log 3 +
        ∑ i ∈ O x n, u * (v i : ℝ) := by
      rw [← mul_sum, ← Nat.cast_sum]
      change _ + (b : ℝ) * ((∑ i ∈ O x n, v i : ℕ) : ℝ) / (8 * (k : ℝ) * (h : ℝ)) = _
      unfold u
      ring
    have scale : 1 / (8 * (h : ℝ)) ≤ (b : ℝ) / (8 * (h : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    rw [form, abs_le]
    constructor <;> linarith only [lower, upper, corr, scale, logId]
  intro h x n b hh hm arc hb bh y A hy hy' _ eq side
  have est := estimate h x n b hh hm arc hb
  have hx := arc.1
  have hx' := arc.2.1
  have hp : 0 < h := by omega
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)]
  constructor
  · intro obs
    rw [abs_le] at est obs
    have half : (b : ℝ) / (4 * (h : ℝ)) = 2 * ((b : ℝ) / (8 * (h : ℝ))) := by ring
    have ln : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have Aeq : A = n+1 := by
      rcases lt_trichotomy A (n+1) with ha|ha|ha
      · have gap := far_double y x h b hp hy hy' xp hx' bh (fun h1 => (side h1).mp)
        have ha' : (A : ℝ) + 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast ha
        exfalso
        linarith only [est.1, obs.2, gap, half, mul_le_mul_of_nonneg_right ha' ln.le]
      · exact ha
      · have gap := far_double x y h b hp hx hx' yp hy' bh (fun h1 => (side h1).mpr)
        have ha' : ((n+1 : ℕ) : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast ha
        exfalso
        linarith only [est.2, obs.1, gap, half, mul_le_mul_of_nonneg_right ha' ln.le]
    subst A
    refine ⟨?_, rfl⟩
    rcases lt_trichotomy y x with hlt|heq|hgt
    · have gap := far_same y x h b hp yp hx' hb hlt eq
      exfalso
      linarith only [gap, half, est.2, obs.1]
    · exact heq
    · have gap := far_same x y h b hp xp hy' hb hgt eq.symm
      exfalso
      linarith only [gap, half, est.1, obs.2]
  · rintro ⟨rfl, rfl⟩
    rw [← sub_sub]
    exact est

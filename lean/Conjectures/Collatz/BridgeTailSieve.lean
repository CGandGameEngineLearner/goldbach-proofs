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

private theorem scaled_gap (u v h d : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hh : 0 < h) (hd : 0 ≤ d) (vmax : v ≤ 4*h) (gap : 4*d ≤ v-u) :
    d ≤ h * (Real.log v - Real.log u) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_gap hu hv) hh.le)
  rw [← mul_div_assoc, le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left vmax hd, mul_le_mul_of_nonneg_left gap hh.le]

private theorem layer_gap (h x N A d : ℕ) (hh : 3 ≤ h) (hx : h < x) (hx' : x < 2*h)
    (hd : 4*d = Nat.dist (3*h+1) (2*x)) :
    let L := Real.log (3 * (h : ℝ)+1) - Real.log 2 - Real.log (x : ℝ)
    let D := L + (N : ℝ)*Real.log 2 - (A : ℝ)*Real.log 2
    (d : ℝ) ≤ (h : ℝ)*D ∨ (d : ℝ) ≤ -((h : ℝ)*D) := by
  intro L D
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have dp : (0:ℝ) ≤ d := by positivity
  have hi : 3 * (h : ℝ)+1 ≤ 4*h := by exact_mod_cast (show 3*h+1 ≤ 4*h by omega)
  have ln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold Nat.dist at hd
  unfold D L
  rcases lt_trichotomy A N with ha|ha|ha
  · left
    have h1 : (x : ℝ) + 4*d ≤ 3*h+1 := by exact_mod_cast (show x+4*d ≤ 3*h+1 by omega)
    have gap := scaled_gap _ _ _ _ xp (by positivity) hp dp hi (by linarith only [h1])
    have ha' : (A : ℝ) + 1 ≤ N := by exact_mod_cast ha
    have cmp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' ln) hp.le
    linarith only [gap, cmp]
  · subst A
    rcases le_total (2*x) (3*h+1) with hle|hle
    · left
      have h1 : 2 * (x : ℝ) + 4*d ≤ 3*h+1 := by exact_mod_cast (show 2*x+4*d ≤ 3*h+1 by omega)
      have gap := scaled_gap (2*x) _ _ _ (by positivity) (by positivity) hp dp hi (by linarith only [h1])
      rw [Real.log_mul (by norm_num) xp.ne'] at gap
      linarith only [gap]
    · right
      have h1 : 3 * (h : ℝ) + 1 + 4*d ≤ 2*x := by exact_mod_cast (show 3*h+1+4*d ≤ 2*x by omega)
      have h2 : 2 * (x : ℝ) ≤ 4*h := by exact_mod_cast (show 2*x ≤ 4*h by omega)
      have gap := scaled_gap (3*h+1) _ _ _ (by positivity) (by positivity) hp dp h2 (by linarith only [h1])
      rw [Real.log_mul (by norm_num) xp.ne'] at gap
      linarith only [gap]
  · right
    have ha' : (N : ℝ) + 1 ≤ A := by exact_mod_cast ha
    have cmp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' ln) hp.le
    have h1 : 4 * (d : ℝ) ≤ h := by exact_mod_cast (show 4*d ≤ h by omega)
    have h2 : 3 * (h : ℝ) + 1 ≤ 3*x := by exact_mod_cast (show 3*h+1 ≤ 3*x by omega)
    have gap := log_gap (a := 3*h+1) (b := 2*(2*x)) (by positivity) (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) xp.ne'] at gap
    have quarter : (1:ℝ)/4 ≤ (2*(2*x)-(3*h+1 : ℝ))/(2*(2*x)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [h2]
    have g := mul_le_mul_of_nonneg_left (quarter.trans gap) hp.le
    linarith only [h1, g, cmp]

private theorem layer_weight (h x N A d : ℕ) (f : ℝ) (hh : 3 ≤ h)
    (hx : h < x) (hx' : x < 2*h) (hd : 4*d = Nat.dist (3*h+1) (2*x)) (dp : 0 < d)
    (est : |f - (N : ℝ) * Real.log 2 -
        (Real.log (3 * (h : ℝ) + 1) - Real.log 2 - Real.log (x : ℝ))| ≤
        1 / (8 * (h : ℝ))) :
    1 / (1 + 16 * ((h : ℝ) * (f - (A : ℝ) * Real.log 2)) ^ 2) ≤
      4 / (49 * (d : ℝ)^2) := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast dp
  have e := mul_le_mul_of_nonneg_left est hp.le
  rw [show (h : ℝ)*(1/(8*h : ℝ)) = 1/8 by field_simp, ← abs_of_pos hp, ← abs_mul,
    abs_le] at e
  rw [abs_of_pos hp] at e
  have bound : 7 * (d : ℝ) / 8 ≤ |(h : ℝ)*(f - (A : ℝ)*Real.log 2)| := by
    rcases layer_gap h x N A d hh hx hx' hd with hg|hg
    · refine le_trans ?_ (le_abs_self _)
      linarith only [d1, e.1, hg]
    · refine le_trans ?_ (neg_le_abs _)
      linarith only [d1, e.2, hg]
  have sq := pow_le_pow_left₀ (by positivity) bound 2
  rw [sq_abs] at sq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq]

private theorem layer_sum (s : Finset ℕ) (m : ℕ) (hm : 0 < m) (hs : ∀ d ∈ s, m ≤ d) :
    (∑ d ∈ s, 4 / (49 * (d : ℝ)^2)) ≤ 8 / (49 * (m : ℝ)) := by
  induction s using Finset.induction_on_min generalizing m with
  | empty => rw [sum_empty]; positivity
  | insert a s lt ih =>
    have ha := hs a (mem_insert_self _ _)
    have hp := hm.trans_le ha
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast hp
    have tail := ih (a+1) (by omega) lt
    push_cast at tail
    rw [sum_insert (fun h => (lt_irrefl _) (lt a h))]
    calc
      _ ≤ 4 / (49 * (a : ℝ)^2) + 8 / (49 * ((a : ℝ)+1)) := add_le_add le_rfl tail
      _ ≤ 8 / (49 * (a : ℝ)) := by field_simp; linarith only [h1]
      _ ≤ _ := by gcongr

theorem Conjectures.Collatz.BridgeTailSieve : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); let S : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t => ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2); let W : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z => 1 / (1 + 16 * ((h : ℝ) * (F h z.1 z.2 1 - (a z.1 : ℝ) * Real.log 2)) ^ 2); ∀ h t R : ℕ, 3 ≤ h → h % 4 = 3 → ∀ a : ℕ → ℕ, let B := (S h t).filter (fun z => 4 * R < Nat.dist (3 * h + 1) (2 * z.1)); 49 * ((R : ℝ) + 1) * (∑ z ∈ B, W h a z) ≤ 16)) := by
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
  intro S W h t R hh hm a B
  let d (z : ℕ × ℕ) := Nat.dist (3*h+1) (2*z.1) / 4
  have info (z : ℕ × ℕ) (hz : z ∈ B) :
      Arc h z.1 z.2 ∧ 4*d z = Nat.dist (3*h+1) (2*z.1) ∧ R+1 ≤ d z := by
    obtain ⟨hs,hgt⟩ := mem_filter.mp hz
    have arc : Arc h z.1 z.2 := (mem_filter.mp hs).2
    have odd := arc.2.2.1
    refine ⟨arc, ?_⟩
    unfold d
    unfold Nat.dist at *
    omega
  have unique (x i j : ℕ) (hi : Arc h x i) (hj : Arc h x j) : i = j := by
    obtain ⟨_, _, _, _, ei, fi⟩ := hi
    obtain ⟨_, _, _, _, ej, fj⟩ := hj
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((fj i lt).ne ei.symm).elim
    · exact eq
    · exact ((fi j gt).ne ej.symm).elim
  let left (z : ℕ × ℕ) := 2*z.1 ≤ 3*h+1
  have side_bound (s : Finset (ℕ × ℕ)) (hs : s ⊆ B)
      (same : ∀ z ∈ s, ∀ w ∈ s, left z ↔ left w) :
      (∑ z ∈ s, W h a z) ≤ 8 / (49 * ((R : ℝ)+1)) := by
    have inj : Set.InjOn d ↑s := by
      intro z hz w hw eq
      obtain ⟨az,dz,_⟩ := info z (hs hz)
      obtain ⟨aw,dw,_⟩ := info w (hs hw)
      have lr := same z hz w hw
      have he : z.1 = w.1 := by
        unfold left at lr
        unfold Nat.dist at dz dw
        omega
      rw [he] at az
      exact Prod.ext he (unique w.1 _ _ az aw)
    have tail := layer_sum (s.image d) (R+1) (by omega) (by
      intro r hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      exact (info z (hs hz)).2.2)
    rw [sum_image inj, Nat.cast_add, Nat.cast_one] at tail
    refine le_trans (sum_le_sum ?_) tail
    intro z hz
    obtain ⟨arc,hd,gt⟩ := info z (hs hz)
    have est := estimate h z.1 z.2 1 hh hm arc (by decide)
    rw [Nat.cast_one] at est
    exact layer_weight h z.1 (z.2+1) (a z.1) (d z) (F h z.1 z.2 1) hh arc.1 arc.2.1 hd
      (by omega) est
  have l := side_bound (B.filter left) (filter_subset _ _) (by
    intro z hz w hw
    exact iff_of_true (mem_filter.mp hz).2 (mem_filter.mp hw).2)
  have r := side_bound (B.filter (fun z => ¬left z)) (filter_subset _ _) (by
    intro z hz w hw
    exact iff_of_false (mem_filter.mp hz).2 (mem_filter.mp hw).2)
  have combined := add_le_add l r
  rw [sum_filter_add_sum_filter_not, ← add_div, show (8:ℝ)+8 = 16 by norm_num,
    le_div_iff₀ (by positivity)] at combined
  rw [mul_comm]
  exact combined

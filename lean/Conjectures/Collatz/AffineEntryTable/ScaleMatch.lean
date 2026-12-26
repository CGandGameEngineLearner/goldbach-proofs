import Conjectures.Collatz.AffineEntryTable.RecordScale
import Conjectures.Collatz.AffineEntryTable.ScaleRotation
import Mathlib.Data.Nat.Find

open Finset AnchorFusion
noncomputable section
namespace EntryTable

lemma ninth {h : ℕ} (hh : 0 < h) : ∃ n : ℕ, 0 < n ∧ n^9 ≤ h ∧ h < (n+1)^9 := by
  let P (k : ℕ) := k^9 ≤ h
  let n := Nat.findGreatest P h
  have a : P 1 := by simpa [P] using (show 1 ≤ h from hh)
  have v : 1 ≤ n := Nat.le_findGreatest hh a
  refine ⟨n,v,Nat.findGreatest_spec hh a,?_⟩
  by_contra! e
  have k : n+1 ≤ h := (Nat.le_self_pow (by decide : 9 ≠ 0) _).trans e
  have u : n+1 ≤ n := Nat.le_findGreatest k (show P (n+1) from e)
  omega

lemma root_nine {n h : ℕ} (u : n^9 ≤ h) : (n:ℝ)^4 * Real.sqrt n ≤ Real.sqrt h := by
  have w : (n:ℝ)^9 ≤ h := by exact_mod_cast u
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact le_trans (by right;ring) w

lemma root_one {n h : ℕ} (hn : 0 < n) (u : n^9 ≤ h) : (n:ℝ) ≤ Real.sqrt h := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast (Nat.pow_le_pow_right hn (by decide : 2 ≤ 9)).trans u

lemma theta {X Y : ℕ} (hx : 0 < X) (xy : X ≤ Y) (yx : Y ≤ 2*X) :
    0 ≤ (Real.log Y-Real.log X)/Real.log 2 ∧
      (Real.log Y-Real.log X)/Real.log 2 ≤ 1 := by
  have x : 0 < (X:ℝ) := by positivity
  have y : 0 < (Y:ℝ) := by exact_mod_cast hx.trans_le xy
  have u := Real.log_le_log x (show (X:ℝ) ≤ Y by exact_mod_cast xy)
  have v := Real.log_le_log y (show (Y:ℝ) ≤ 2*X by exact_mod_cast yx)
  rw [Real.log_mul (by norm_num) x.ne'] at v
  exact ⟨div_nonneg (sub_nonneg.mpr u) log_two.le,
    (div_le_one log_two).mpr (by linarith)⟩

lemma log_diff {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y) (a b : ℕ) :
    |Real.log ((2^a*Y:ℕ):ℝ)-Real.log ((3^b*X:ℕ):ℝ)| =
      |(Real.log Y-Real.log X)/Real.log 2 + a - b*α| * Real.log 2 := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  conv_rhs => rhs;rw [← abs_of_pos log_two]
  rw [← abs_mul]
  congr 1
  unfold α
  have e := log_two
  field_simp
  ring

lemma budget {n h m : ℕ} {R B u : ℝ} (hr : 0 < R) (hb : 0 < B)
    (hn : 0 < n) (nh : n^9 ≤ h) (e : u ≤ B*m*n^3*Real.sqrt n) :
    u * R ≤ (B*R)*((m:ℝ)/n)*Real.sqrt h := by
  calc
    _ ≤ B*m*n^3*Real.sqrt n*R := mul_le_mul_of_nonneg_right e hr.le
    _ = (B*R)*((m:ℝ)/n)*((n:ℝ)^4*Real.sqrt n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_nine nh) (by positivity)

variable {R B : ℝ} {D : Test} {t h X Y n : ℕ}

lemma couple (hr : 0 < R) (c : Costs R) (hb : 0 < B) (rot : Rotate B)
    (s : stage t h X) (ht : D.S ⊆ Icc 1 t) (hn : 0 < n) (nh : n^9 ≤ h)
    (xy : X ≤ Y) (yx : Y ≤ 2*X) (i j : ℕ) :
    |av D i j Y - av D 0 0 X| ≤ (B*R+2*Real.log 2)*((D.m:ℝ)/n) := by
  obtain ⟨t0,t1⟩ := theta s.pos xy yx
  obtain ⟨a,b,ar,br,v,u⟩ := rot D.m n (i % D.m) (j % D.m) _
    (Nat.mod_lt _ D.mp) (Nat.mod_lt _ D.mp) hn t0 t1
  have ax : 0 < X := s.pos
  have ay : 0 < Y := ax.trans_le xy
  have p : 0 < h := by exact lt_of_lt_of_le (by positivity) nh
  have w := change_av D 0 b (X := 3^b*X) (Y := 2^a*Y) (by positivity) (by positivity)
  rw [log_diff ax ay] at w
  have z := mul_le_mul_of_nonneg_right
    (w.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right v log_two.le) (by norm_num))) (Real.sqrt_nonneg (h:ℝ))
  have x := iterate_two hr c s ht xy 0 b a
  have y := iterate_three hr c s ht le_rfl 0 0 b
  rw [Nat.zero_add] at x y
  have f : av D a b Y = av D i j Y := by rw [av,av,mass_res D a b i j Y ar br]
  rw [f,abs_sub_comm] at x
  have k := budget hr hb hn nh u
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt h by positivity)
  have l := abs_sub_le (av D i j Y) (av D 0 b (2^a*Y)) (av D 0 0 X)
  have r := abs_sub_le (av D 0 b (2^a*Y)) (av D 0 b (3^b*X)) (av D 0 0 X)
  linarith only [x,y,z,k,mul_le_mul_of_nonneg_right l (Real.sqrt_nonneg (h:ℝ)),
    mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg (h:ℝ))]

def Linear (K : ℝ) := ∀ (D : Test) (t h X n : ℕ), stage t h X → D.S ⊆ Icc 1 t →
    0 < n → n^9 ≤ h → ∀ i j Y : ℕ, Y ≤ 2*X →
      |mass D i j Y - (Y:ℝ)*av D 0 0 X| ≤ K*((D.m:ℝ)/n)*X

lemma linear (sep : ∃ c : ℝ, 0 < c ∧ Sep c) :
    ∃ K : ℝ, 0 < K ∧ Linear K := by
  obtain ⟨R,hr,c⟩ := costs
  obtain ⟨B,hb,rot⟩ := rotation sep
  let U := B*R+2*Real.log 2
  have hp := log_two
  have hu : 0 < U := by unfold U;positivity
  let K := 2*U+2*R
  have hk : 0 < K := by unfold K;positivity
  refine ⟨K,hk,fun D t h X n s ht hn nh i j Y yx => ?_⟩
  let d := (D.m:ℝ)/n
  have mp := D.mp
  have hd : 0 < d := by unfold d;positivity
  have hx := s.pos
  change |mass D i j Y - (Y:ℝ)*av D 0 0 X| ≤ K*d*X
  generalize he : X-Y = v
  induction v using Nat.strong_induction_on generalizing i j Y with
  | ind v ih =>
    by_cases hy : Y = 0
    · simp only [hy,mass,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_self,abs_zero]
      positivity
    have y : 0 < (Y:ℝ) := by positivity
    rcases le_or_gt X Y with xy|xy
    · have e : |av D i j Y - av D 0 0 X| ≤ U*d :=
        couple hr c hb rot s ht hn nh xy yx i j
      rw [show mass D i j Y - Y*av D 0 0 X =
        (av D i j Y - av D 0 0 X)*Y by unfold av;field_simp,abs_mul,abs_of_pos y]
      calc
        _ ≤ U*d*(2*X) := mul_le_mul e (by exact_mod_cast yx) y.le (by positivity)
        _ = 2*U*d*X := by ring
        _ ≤ _ := by dsimp [K];gcongr;linarith
    · let r := i+D.m-1
      have a := ih (X-2*Y) (by omega) r j (2*Y) (by omega) rfl
      push_cast at a
      have b := (c D t h X s ht r j Y).1
      rw [mass_res D (r+1) j i j Y (prev D i) rfl] at b
      have sm : 1 ≤ d*Real.sqrt h := by
        have z : (1:ℝ) ≤ D.m := by exact_mod_cast mp
        calc
          _ = (1:ℝ)/n*n := by field_simp
          _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right z (by positivity))
            (root_one hn nh) (by positivity) hd.le
      have v1 : |mass D r j (2*Y)-2*mass D i j Y| ≤ K*d*X := by
        apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt h from
          lt_of_lt_of_le (by positivity : (0:ℝ) < n) (root_one hn nh))
        apply b.trans
        have e : (Y:ℝ) ≤ X := by exact_mod_cast xy.le
        calc
          _ ≤ R*(X+(X:ℝ)) := by gcongr
          _ ≤ K*X := by dsimp [K];linarith only [show 0 ≤ U*X by positivity]
          _ ≤ K*X*(d*Real.sqrt h) := le_mul_of_one_le_right (by positivity) sm
          _ = _ := by ring
      rw [abs_le] at a v1 ⊢
      constructor <;> linarith only [a.1,a.2,v1.1,v1.2]

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

variable {D : Test} {t h X l a k : ℕ}

lemma cube_linear (hl : 0 < l) : 1+Real.log l ≤ cube l := by
  unfold cube
  have p := Real.log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast hl)
  exact le_self_pow₀ (by linarith) (by decide)

lemma cube_double (hl : 0 < l) : cube (2*l) ≤ (1+Real.log 2)^3*cube l := by
  have p := Real.log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast hl)
  have u := log_two
  unfold cube
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [mul_nonneg p u.le]

lemma bill_first (s : stage t h X) (hl : 0 < l) (le : l ≤ 2*X) :
    (l:ℝ)*Real.sqrt h ≤ (2*(1+1/Real.log 2))*X*cube l := by
  have c := cube_ge hl
  have p := log_two
  have g : 1 ≤ 2*((1:ℝ)+1/Real.log 2) := by
    linarith only [show 0 < 1/Real.log 2 by positivity]
  have cp := zero_lt_one.trans_le c
  rcases le_or_gt l (2^h) with u|u
  · have lt : l ≤ t*2^h := u.trans (Nat.le_mul_of_pos_left _ s.1)
    calc
      _ ≤ (t:ℝ)*2^h*Real.sqrt h := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast lt) (by positivity)
      _ ≤ X := s.short
      _ ≤ _ := by
        apply le_trans (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) X) g)
        exact le_mul_of_one_le_right (by positivity) c
  · have e : (2:ℝ)^h ≤ l := by exact_mod_cast u.le
    have b := Real.log_le_log (by positivity) e
    rw [Real.log_pow] at b
    have d : (h:ℝ) ≤ (1/Real.log 2)*cube l := by
      rw [one_div,inv_mul_eq_div]
      exact (le_div_iff₀ p).mpr (by linarith only [b,cube_linear hl])
    have z : Real.sqrt h ≤ (1+1/Real.log 2)*cube l := by
      have r : Real.sqrt h ≤ (h:ℝ)+1 := Real.sqrt_le_iff.mpr
        ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) h]⟩
      linarith only [d,c,r]
    calc
      _ ≤ (2*X:ℝ)*((1+1/Real.log 2)*cube l) :=
        mul_le_mul (by exact_mod_cast le) z (by positivity) (by positivity)
      _ = _ := by ring

def Grid (A : ℝ) := ∀ (D : Test) (t h X l a k : ℕ), stage t h X →
  D.S ⊆ Icc 1 t → 0 < l → a+k*l ≤ 2*X →
    |error D a l k| * Real.sqrt h ≤ A*X*cube l

theorem grid : ∃ A : ℝ, 0 < A ∧ Grid A := by
  obtain ⟨C,hC,b⟩ := coverage
  have p := log_two
  let A := 4*(1+1/Real.log 2)+6*C*(1+Real.log 2)^3
  have hp : 0 < A := by unfold A;positivity
  refine ⟨A,hp,fun D t h X l a k s ht hl ak => ?_⟩
  have cp := zero_lt_one.trans_le (cube_ge hl)
  by_cases hk : k = 0
  · simp only [hk,error,block,range_zero,sum_empty,zero_mul,add_zero,sub_self,mul_zero,abs_zero]
    positivity
  have ll : l ≤ 2*X := (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans (by omega)
  have u := bill_first s hl ll
  have w := (mul_le_mul_of_nonneg_right (fees_mono t h (2*l) ak)
    (Real.sqrt_nonneg (h:ℝ))).trans (b t h X (2*l) (2*X) s (by omega))
  push_cast at w
  have y := mul_le_mul_of_nonneg_left (cube_double hl)
      (show 0 ≤ C*(X+2*(X:ℝ)) by positivity)
  apply (mul_le_mul_of_nonneg_right (total_charge ht hl a h k)
    (Real.sqrt_nonneg _)).trans
  unfold A
  linarith only [u,w,y]

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

def row (S : Finset ℕ) (X m l a k v r s : ℕ) :=
  (l:ℝ)*G S m l a k v r s - (k:ℝ)*l*F S X v/(2*X*(m:ℝ)^2)

def discrepancy (S : Finset ℕ) (X m l a k : ℕ) :=
  ∑ v ∈ S, ∑ r ∈ range m, ∑ s ∈ range m, |row S X m l a k v r s|

def mean (D : Test) (X : ℕ) :=
  (∑ i ∈ range D.m, ∑ j ∈ range D.m, mass D i j (2*X))/(2*X*(D.m:ℝ)^2)

lemma dual (D : Test) {l : ℕ} (hl : 0 < l) (a k X : ℕ) :
    (∑ v ∈ D.S, ∑ r ∈ range D.m, ∑ s ∈ range D.m,
      D.g v r s * row D.S X D.m l a k v r s) =
      block D a l k - k*(l:ℝ)*mean D X := by
  unfold mean row
  rw [← table_sum D hl a k,← mass_sum D X]
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  simp only [div_eq_mul_inv,Finset.sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def sign (z : ℝ) := if z < 0 then (-1:ℝ) else 1
lemma sign_le (z : ℝ) : |sign z| ≤ 1 := by unfold sign; split <;> norm_num
lemma sign_ok (z : ℝ) : sign z * z = |z| := by
  unfold sign
  split
  · rename_i h; rw [abs_of_neg h,neg_one_mul]
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h),one_mul]

lemma represent (S : Finset ℕ) {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (a k X : ℕ) :
    ∃ D : Test, D.S = S ∧ D.m = m ∧
      discrepancy S X m l a k = |block D a l k - k*(l:ℝ)*mean D X| := by
  let D : Test := ⟨m,S,fun v r s => sign (row S X m l a k v r s),hm,
      fun _ _ _ => sign_le _⟩
  refine ⟨D,rfl,rfl,?_⟩
  rw [← dual D hl]
  change discrepancy S X m l a k =
    |∑ v ∈ S, ∑ r ∈ range m, ∑ s ∈ range m,
      sign (row S X m l a k v r s) * row S X m l a k v r s|
  simp only [sign_ok]
  exact (abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _)).symm

lemma unif_average (D : Test) {X : ℕ} {u v : ℝ} (hx : 0 < X)
    (e : ∀ i j : ℕ, |mass D i j (2*X)-2*X*u| ≤ v) :
    |mean D X-u| *  (2*X) ≤ v := by
  have mp := D.mp
  have eq : mean D X-u =
      (∑ i ∈ range D.m, ∑ j ∈ range D.m, (mass D i j (2*X)-2*X*u))/(2*X*(D.m:ℝ)^2) := by
    simp only [mean,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have b :
      |∑ i ∈ range D.m, ∑ j ∈ range D.m, (mass D i j (2*X)-2*X*u)| ≤ (D.m:ℝ)^2*v := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have a : (∑ _i ∈ range D.m, ∑ _j ∈ range D.m, v) = (D.m:ℝ)^2*v := by
      simp only [sum_const,card_range,nsmul_eq_mul];ring
    rw [← a]
    exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => e i j)
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < 2*(X:ℝ)*D.m^2),div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 2*X)).trans_eq (by ring)

lemma crude (D : Test) {X l a k : ℕ} (hx : 0 < X) (ak : a+k*l ≤ 2*X) :
    |block D a l k - k*(l:ℝ)*mean D X| ≤ 4*X := by
  have e : |mean D X-0| * (2*X) ≤ 2*X := unif_average D hx (fun i j => by
    simpa using mass_le D i j (2*X))
  rw [sub_zero] at e
  have b : (k:ℝ)*l ≤ 2*X := by exact_mod_cast (show k*l ≤ 2*X by omega)
  have c : |block D a l k| ≤ 2*X := by
    rw [block,abs_mul,Nat.abs_cast]
    apply le_trans _ b
    rw [mul_comm (k:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have w : (k:ℝ) = ∑ _j ∈ range k, (1:ℝ) := by simp
    rw [w]
    exact sum_le_sum fun j _ => stamp_le _ _ _ _ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  linarith only [c,e,mul_le_mul_of_nonneg_right b (abs_nonneg (mean D X))]

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

lemma choose_stage {t X : ℕ} (ht : 0 < t) (tx : 2*t ≤ X) :
    ∃ h : ℕ, stage t h X ∧ 0 < Real.log ((X:ℝ)/t) ∧
      Real.log ((X:ℝ)/t) ≤ 2*((h:ℝ)+1) := by
  let h := Nat.log 4 (X/t)
  have a : 0 < X/t := Nat.div_pos (by omega) ht
  have b : t*4^h ≤ X := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le ht).mp (Nat.pow_log_le_self 4 a.ne')
  have u : X < 4^(h+1)*t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have p : 1 < (X:ℝ)/t := (one_lt_div (by positivity)).mpr
    (by exact_mod_cast (show t < X by omega))
  refine ⟨h,⟨ht,b⟩,Real.log_pos p,?_⟩
  have d := Real.log_le_log (zero_lt_one.trans p)
    ((div_le_iff₀ (by positivity : (0:ℝ) < t)).mpr
      (show (X:ℝ) ≤ 4^(h+1)*t by exact_mod_cast u.le))
  have l : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at d
  exact d.trans ((mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (h:ℝ)+1)).trans_eq
    (mul_comm _ _))

def rate (m : ℕ) (z : ℝ) := ((m:ℝ)^9 / z) ^ ((1:ℝ)/9)

lemma price {n : ℕ} {z : ℝ} (m : ℕ) (hn : 0 < n) (hz : 0 < z)
    (up : z ≤ 2*((n:ℝ)+1)^9) : (m:ℝ)/n ≤ 4*rate m z := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b : z ≤ 4^9*(n:ℝ)^9 := by
    calc
      _ ≤ 2*((n:ℝ)+1)^9 := up
      _ ≤ 2*(2*(n:ℝ))^9 := by gcongr;linarith
      _ = (2*2^9)*(n:ℝ)^9 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have e : (rate m z)^9 = (m:ℝ)^9/z := by
    rw [rate,← Real.rpow_mul_natCast (by positivity)];norm_num
  have p : 0 ≤ rate m z := by unfold rate;positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 9 ≠ 0)).mp
  rw [div_pow,mul_pow,e,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) hz]
  calc
    _ ≤ (m:ℝ)^9 * (4^9*(n:ℝ)^9) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

lemma pay_grid {h l : ℕ} {z A e : ℝ} (he : 0 ≤ e)
    (hh : 0 < h) (hz : 0 < z) (up : z ≤ 2*((h:ℝ)+1))
    (b : e*Real.sqrt h ≤ A*cube l) : e ≤ 2*A*(cube l/Real.sqrt z) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have u : Real.sqrt z ≤ 2*Real.sqrt h := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hz.le,mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left u he,b]

lemma param {A K : ℝ} (hk : 0 < K) (g : Grid A) (lm : Linear K)
    (D : Test) {X t h l a k n : ℕ} {z : ℝ} (s : stage t h X)
    (ht : D.S ⊆ Icc 1 t) (hl : 0 < l) (ak : a+k*l ≤ 2*X)
    (hn : 0 < n) (nh : n^9 ≤ h) (un : h < (n+1)^9)
    (hz : 0 < z) (uz : z ≤ 2*((h:ℝ)+1)) :
    |block D a l k - k*(l:ℝ)*mean D X| ≤
      2*A*X*(cube l/Real.sqrt z)+12*K*X*rate D.m z := by
  have b := g D t h X l a k s ht hl ak
  have w : |error D a l k| ≤ 2*(A*X)*(cube l/Real.sqrt z) :=
    pay_grid (abs_nonneg _) (lt_of_lt_of_le (by positivity) nh) hz uz b
  have p := lm D t h X n s ht hn nh
  have x := p 0 0 (a+k*l) ak
  have y := p 0 0 a (by omega)
  push_cast at x
  have r := unif_average D (u := av D 0 0 X) (v := K*((D.m:ℝ)/n)*X) s.pos
    (fun i j => by simpa only [Nat.cast_mul,Nat.cast_ofNat] using p i j (2*X) le_rfl)
  have kl : (k:ℝ)*l ≤ 2*X := by exact_mod_cast (show k*l ≤ 2*X by omega)
  have q : |(k:ℝ)*l*(mean D X-av D 0 0 X)| ≤ K*((D.m:ℝ)/n)*X := by
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,mul_comm]
    exact (mul_le_mul_of_nonneg_left kl (abs_nonneg _)).trans r
  have e := price D.m hn hz (uz.trans (mul_le_mul_of_nonneg_left
    (show (h:ℝ)+1 ≤ ((n:ℝ)+1)^9 by exact_mod_cast (show h+1 ≤ (n+1)^9 from un)) (by norm_num)))
  have j := mul_le_mul_of_nonneg_left e (show 0 ≤ K*X by positivity)
  unfold error at w
  rw [abs_le] at w x y q ⊢
  constructor <;> linarith only [j,w.1,w.2,x.1,x.2,y.1,y.2,q.1,q.2]

end EntryTable
end

open Finset AnchorFusion
noncomputable section
namespace EntryTable

theorem improved (sep : ∃ c : ℝ, 0 < c ∧ Sep c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X t m l a k : ℕ) (S : Finset ℕ),
      0 < t → 2*t ≤ X → 0 < m → 0 < l → a+k*l ≤ 2*X → S ⊆ Icc 1 t →
      ∀ z : ℝ, z = Real.log ((X:ℝ)/t) →
      discrepancy S X m l a k ≤ C*X*(rate m z + cube l/Real.sqrt z) := by
  obtain ⟨K,hk,lm⟩ := linear sep
  obtain ⟨A,ha,g⟩ := grid
  let C := 16+2*A+12*K
  have p : 0 < C := by unfold C;positivity
  refine ⟨C,p,fun X t m l a k S ht tx hm hl ak sub z ez => ?_⟩
  obtain ⟨h,s,hz,uz⟩ := choose_stage ht tx
  rw [← ez] at hz uz
  obtain ⟨D,ds,dm,e⟩ := represent S hm hl a k X
  rw [e,← dm]
  have r : 0 ≤ rate D.m z := by unfold rate;positivity
  have q := zero_lt_one.trans_le (cube_ge hl)
  have cp : 0 ≤ (X:ℝ)*(cube l/Real.sqrt z) := by positivity
  have rp : 0 ≤ (X:ℝ)*rate D.m z := by positivity
  have ua : 0 ≤ (C-2*A)*(X*(cube l/Real.sqrt z)) :=
    mul_nonneg (by unfold C;linarith) cp
  have uk : 0 ≤ (C-12*K)*(X*rate D.m z) := mul_nonneg (by unfold C;linarith) rp
  rcases Nat.eq_zero_or_pos h with h0|hh
  · have u : (1:ℝ) ≤ (D.m:ℝ) := by exact_mod_cast D.mp
    have v := price D.m (by decide : 0 < 1) hz (by rw [h0] at uz;norm_num at uz ⊢;linarith)
    rw [Nat.cast_one,div_one] at v
    have w := mul_le_mul_of_nonneg_left (u.trans v) (Nat.cast_nonneg (α := ℝ) X)
    have j : 0 ≤ (C-16)*(X*rate D.m z) := mul_nonneg (by unfold C;linarith) rp
    have y := crude D s.pos ak
    linarith only [y,w,j,mul_nonneg p.le cp]
  · obtain ⟨n,hn,nh,un⟩ := ninth hh
    have v := param hk g lm D s (by rwa [ds]) hl ak hn nh un hz uz
    linarith only [ua,uk,v]

theorem result (sep : ∃ c : ℝ, 0 < c ∧ Sep c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X t m l a k : ℕ) (S : Finset ℕ),
      0 < t → 2*t ≤ X → 0 < m → 0 < l → a+k*l ≤ 2*X → S ⊆ Icc 1 t →
      let z := Real.log ((X:ℝ)/t)
      discrepancy S X m l a k ≤ C*X*(Real.rpow ((m:ℝ)^11/z) (1/9) +
        (1+Real.log l)^3/Real.sqrt z) := by
  obtain ⟨C,hc,w⟩ := improved sep
  refine ⟨C,hc,fun X t m l a k S ht tx hm hl ak sub => ?_⟩
  obtain ⟨_,_,hz,_⟩ := choose_stage ht tx
  apply (w X t m l a k S ht tx hm hl ak sub _ rfl).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ m from hm)) (by decide)) hz.le

end EntryTable
end

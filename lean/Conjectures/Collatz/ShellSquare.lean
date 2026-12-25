import Mathlib
import Conjectures.Collatz.ShellProductDrift
import Conjectures.Collatz.ShellCensoredJensen
import Conjectures.Collatz.ShellWeightReserve

open Finset

namespace StripTransport

/-- The mixed difference of a minimum is the mass carried by translating
one cumulative interval to overlap another. -/
private noncomputable def flow (F : ℕ → ℝ) (T : ℝ) (i j : ℕ) : ℝ :=
  (min (F (i+1)) (T+F (j+1)) - min (F i) (T+F (j+1))) -
  (min (F (i+1)) (T+F j) - min (F i) (T+F j))

section Flow

variable {F : ℕ → ℝ} {T : ℝ} {i j K : ℕ}

private lemma positive (hi : F i ≤ F (i+1)) (hj : F j ≤ F (j+1)) :
    0 ≤ flow F T i j := by
  unfold flow
  simp only [min_def]
  split_ifs <;> linarith

private lemma active (hi : F i ≤ F (i+1)) (hj : F j ≤ F (j+1)) (h : 0 < flow F T i j) :
    F i < F (i+1) ∧ F j < F (j+1) ∧ T+F j < F (i+1) ∧ F i < T+F (j+1) := by
  unfold flow at h
  refine ⟨hi.lt_of_ne (by intro a; rw [a] at h; linarith),
    hj.lt_of_ne (by intro a; rw [a] at h;linarith),?_,?_⟩
  · by_contra! a
    have b : F (i+1) ≤ T+F (j+1) := by linarith
    rw [min_eq_left b,min_eq_left (hi.trans b),min_eq_left a,min_eq_left (hi.trans a)] at h
    linarith
  · by_contra! a
    have b : T+F j ≤ F i := by linarith
    rw [min_eq_right (a.trans hi),min_eq_right a,min_eq_right (b.trans hi),min_eq_right b] at h
    linarith

private lemma row (base : F 0 = 0) (ht : 0 ≤ T) (lo : T ≤ F i ∨ F i = F (i+1))
    (hi : F i ≤ F (i+1)) (last : F (i+1) ≤ F K) :
    ∑ j ∈ range K, flow F T i j = F (i+1)-F i := by
  unfold flow
  rw [sum_range_sub (fun j => min (F (i+1)) (T+F j) - min (F i) (T+F j)) K,base,add_zero]
  rcases lo with a|a
  · have b : F (i+1) ≤ T + F K := by linarith
    rw [min_eq_left b,min_eq_left (hi.trans b),min_eq_right (a.trans hi),min_eq_right a]
    ring
  · rw [a];ring

private lemma column (base : F 0 = 0) (ht : 0 ≤ T)
    (hj : F j ≤ F (j+1)) (a : 0 ≤ F j) :
    ∑ i ∈ range K, flow F T i j ≤ F (j+1) - F j := by
  unfold flow
  rw [sum_sub_distrib,sum_range_sub (fun i => min (F i) (T+F (j+1))),
    sum_range_sub (fun i => min (F i) (T+F j)),base,
    min_eq_left (by linarith : (0:ℝ) ≤ T+F (j+1)),min_eq_left (add_nonneg ht a)]
  simp only [min_def]
  split_ifs <;> linarith

/-- At each cut only the last T units of mass can cross. -/
private lemma across (base : F 0 = 0) (ht : 0 ≤ T) {b : ℕ}
    (hb : b ≤ K) (last : F b ≤ F K) :
    ∑ i ∈ Ico b K, ∑ j ∈ range b, flow F T i j ≤ T := by
  have e (i : ℕ) : ∑ j ∈ range b, flow F T i j =
      (min (F (i+1)) (T+F b) - min (F i) (T+F b)) -
      (min (F (i+1)) T - min (F i) T) := by
    unfold flow
    rw [sum_range_sub (fun j => min (F (i+1)) (T+F j) - min (F i) (T+F j)) b,base,add_zero]
  simp only [e]
  rw [sum_sub_distrib,sum_Ico_sub (fun i => min (F i) (T+F b)) hb,
    sum_Ico_sub (fun i => min (F i) T) hb,
    min_eq_left (by linarith : F b ≤ T+F b)]
  linarith only [min_le_right (F K) (T+F b),min_le_min last (le_refl T)]

end Flow


private noncomputable def F (w : ℕ → ℝ) (l r i : ℕ) :=
  ∑ j ∈ range i, if j % l = r then w j else 0

section Stride

variable {w : ℕ → ℝ} {l i j k r K : ℕ}

private lemma start : F w l r 0 = 0 := by simp [F]

private lemma jump (w : ℕ → ℝ) (l r i : ℕ) :
    F w l r (i+1) - F w l r i = if i % l = r then w i else 0 := by
  simp [F,sum_range_succ]

private lemma monoF (hw : ∀ i < K, 0 ≤ w i) {s t : ℕ}
    (a : s ≤ t) (b : t ≤ K) : F w l r s ≤ F w l r t := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono a)
  intro n hn _
  split
  · exact hw n ((mem_range.mp hn).trans_le b)
  · exact le_rfl

private lemma active_mod (h : F w l r i < F w l r (i+1)) : i % l = r := by
  have b := sub_pos.mpr h
  rw [jump] at b
  by_contra ne
  simp [ne] at b

private lemma full_jump (w : ℕ → ℝ) (pl : 0 < l) (res : i % l = r) :
    F w l r (i+l+1) - F w l r (i+1) = w (i+l) := by
  have last : (i+l) % l = r := by simpa using res
  unfold F
  rw [← sum_Ico_eq_sub _ (by omega),sum_eq_single_of_mem (i+l) (mem_Ico.mpr ⟨by omega,by omega⟩),
    ite_eq_left last]
  intro b hb ne
  apply ite_eq_right
  intro eq
  obtain ⟨a,c⟩ := mem_Ico.mp hb
  have d : i ≡ b [MOD l] := res.trans eq.symm
  have := Nat.le_of_dvd (by omega) d.dvd'
  omega

private lemma stride (w : ℕ → ℝ) (pl : 0 < l) (res : j % l = r) (cut : j+k*l = i) :
    F w l r (i+1) - F w l r (j+1) = ∑ b ∈ range k, w (i-b*l) := by
  induction k generalizing i with
  | zero => simp only [Nat.zero_mul,Nat.add_zero] at cut; simp [cut]
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at cut
    subst i
    have res' : (j+k*l) % l = r := by simpa using res
    have t := full_jump w pl res'
    have h := ih rfl
    rw [sum_range_succ']
    simp only [Nat.succ_mul, Nat.zero_mul, Nat.sub_zero, Nat.add_sub_add_right]
    linarith only [t,h]

private lemma bound {a : ℝ} (hw : ∀ i < K, a*l ≤ w i) (pl : 0 < l)
    (res : j % l = r) (cut : j+k*l = i) (hi : i < K) :
    a*(k*l:ℕ) ≤ F w l r (i+1) - F w l r (j+1) := by
  rw [stride w pl res cut]
  calc
    _ = ∑ _ ∈ range k, a*l := by simp;ring
    _ ≤ _ := sum_le_sum fun b _ => hw _ (by omega)

end Stride


/-- A translation in each residue class. At the first admissible row
there is already at least T mass to the left in that class. -/
private lemma initial {K L l i : ℕ} {w : ℕ → ℝ} {a b T : ℝ}
    (pl : 0 < l) (pa : 0 < a)
    (lo : ∀ n < K, a*l ≤ w n) (hi : ∀ n < K, w n ≤ b*l)
    (fit : T + b*l ≤ a*((L:ℝ)-l)) (startAt : L ≤ i) (ik : i < K) :
    T ≤ F w l (i % l) i := by
  have e : i % l + i/l*l = i := by rw [mul_comm (i/l),Nat.mod_add_div]
  have low := bound lo pl (Nat.mod_eq_of_lt (Nat.mod_lt i pl)) e ik
  have h := jump w l (i % l) i
  rw [ite_eq_left rfl] at h
  have cmp : (L:ℝ)-l ≤ ((i/l*l:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show L ≤ i/l*l+l by have := Nat.mod_lt i pl; omega)
  have init : 0 ≤ F w l (i % l) (i % l+1) := by
    rw [← start (w:=w) (r:=i % l) (l:=l)]
    exact monoF (fun n hn => (by positivity : 0 ≤ a*l).trans (lo n hn))
      (by omega) (by omega)
  linarith only [fit,low,h,hi i ik,mul_le_mul_of_nonneg_left cmp pa.le,init]

private lemma locate {K L l i j r : ℕ} {w : ℕ → ℝ} {a b T : ℝ}
    (pl : 0 < l) (pa : 0 < a)
    (lo : ∀ n < K, a*l ≤ w n) (hi : ∀ n < K, w n ≤ b*l)
    (fit : T + b*l ≤ a*((L:ℝ)-l)) (far : b*l < T)
    (ik : i < K) (jk : j < K) (h : 0 < flow (F w l r) T i j) :
    ∃ k : ℕ, j+k*l = i ∧ k*l ≤ L ∧
      (∑ u ∈ range k, w (i-u*l)) ∈ Set.Icc (T-b*l) (T+b*l) := by
  have pw (n) (hn : n < K) := (by positivity : 0 ≤ a*l).trans (lo n hn)
  obtain ⟨li,lj,up,down⟩ := active (monoF pw (Nat.le_succ i) ik) (monoF pw (Nat.le_succ j) jk) h
  have ri := active_mod li
  have rj := active_mod lj
  have ei := jump w l r i
  have ej := jump w l r j
  rw [ite_eq_left ri] at ei
  rw [ite_eq_left rj] at ej
  have ji : j ≤ i := by
    by_contra! t
    have m : F w l r (i+1) ≤ F w l r j := monoF pw t jk.le
    linarith only [m,up,far,hi i ik,pw i ik]
  have eq : j ≡ i [MOD l] := rj.trans ri.symm
  obtain ⟨k,hk⟩ := eq.dvd'
  have cut : j+k*l = i := by rw [mul_comm k,← hk];omega
  have high : F w l r (i+1)-F w l r (j+1) ≤ T+b*l := by linarith only [down,ei,hi i ik]
  refine ⟨k,cut,?_,?_⟩
  · have h1 := bound lo pl rj cut ik
    have c := (mul_le_mul_iff_right₀ pa).mp (h1.trans (high.trans fit))
    exact_mod_cast c.trans (sub_le_self _ (by positivity))
  · rw [← stride w pl rj cut]
    exact ⟨by linarith only [up,ej,hi j jk],high⟩


private lemma crossing {K e : ℕ} {P Q : ℕ → ℕ → ℝ}
    (bound : ∀ i < K, ∀ j < K, P i j ≤ Q i j) (he : e < K-1) :
    (∑ i ∈ range K, ∑ j ∈ range K, if j ≤ e ∧ e < i then P i j else 0) ≤
      ∑ i ∈ Ico (e+1) K, ∑ j ∈ range (e+1), Q i j := by
  have rows : (range K).filter (fun i => e < i) = Ico (e+1) K := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico];omega
  have cols : (range K).filter (fun i => i ≤ e) = range (e+1) := by
    ext i
    simp only [mem_filter,mem_range];omega
  rw [← rows,← cols]
  conv_rhs => rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  by_cases h : e < i
  · rw [ite_eq_left h,sum_filter]
    refine sum_le_sum fun j hj => ?_
    simp only [h,and_true]
    split
    · exact bound i (mem_range.mp hi) j (mem_range.mp hj)
    · exact le_rfl
  · simp [h]

/-- A strip coupling with free translation distance T, arbitrary stride l,
weight bounds [a l,b l], and an integral displacement cap L. -/
private lemma construct {K L l : ℕ} {w : ℕ → ℝ} {a b T : ℝ}
    (pl : 0 < l) (pa : 0 < a) (pb : 0 ≤ b)
    (lo : ∀ n < K, a*l ≤ w n) (hi : ∀ n < K, w n ≤ b*l)
    (fit : T + b*l ≤ a*((L:ℝ)-l)) (far : b*l < T) :
    ∃ p : ℕ → ℕ → ℝ,
      (∀ i ∈ range K, ∀ j ∈ range K, 0 ≤ p i j) ∧
      (∀ i ∈ range K, (∑ j ∈ range K, p i j) = if L ≤ i then w i else 0) ∧
      (∀ j ∈ range K, (∑ i ∈ range K, p i j) ≤ w j) ∧
      (∀ i ∈ range K, ∀ j ∈ range K, 0 < p i j →
        ∃ k : ℕ, j + k*l = i ∧ k*l ≤ L ∧
          (∑ u ∈ range k, w (i-u*l)) ∈ Set.Icc (T-b*l) (T+b*l)) ∧
      (∀ e < K - 1, (∑ i ∈ range K, ∑ j ∈ range K,
        if j ≤ e ∧ e < i then p i j else 0) ≤ T*l) := by
  let Q := fun i j => ∑ r ∈ range l, flow (F w l r) T i j
  let P := fun i j => if L ≤ i then Q i j else 0
  have pt : 0 ≤ T := le_trans (by positivity) far.le
  have pw (n) (hn : n < K) := (by positivity : 0 ≤ a*l).trans (lo n hn)
  have nstep (r i) (ik : i < K) : F w l r i ≤ F w l r (i+1) :=
    monoF pw (Nat.le_succ _) ik
  have nn (i j) (ik : i < K) (jk : j < K) : 0 ≤ Q i j :=
    sum_nonneg fun r _ => positive (nstep r i ik) (nstep r j jk)
  have dominated (i) (ik : i < K) (j) (jk : j < K) : P i j ≤ Q i j := by
    unfold P
    split
    · exact le_rfl
    · exact nn i j ik jk
  have budget (i) : (∑ r ∈ range l, (F w l r (i+1)-F w l r i)) = w i := by
    simp only [jump]
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt i pl))]
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i ik j jk
    unfold P
    split
    · exact nn i j (mem_range.mp ik) (mem_range.mp jk)
    · exact le_rfl
  · intro i ih
    have ik := mem_range.mp ih
    by_cases ok : L ≤ i
    · simp only [P,ok,ite_true,Q]
      rw [sum_comm,← budget i]
      apply sum_congr rfl
      intro r _
      apply row start pt _ (nstep r i ik) (monoF pw ik le_rfl)
      by_cases res : i % l = r
      · subst r
        exact Or.inl (initial pl pa lo hi fit ok ik)
      · exact Or.inr (sub_eq_zero.mp ((jump w l r i).trans (ite_eq_right res))).symm
    · simp [P,ok]
  · intro j hj
    have jk := mem_range.mp hj
    apply (sum_le_sum (fun i hi => dominated i (mem_range.mp hi) j jk)).trans
    unfold Q
    rw [sum_comm,← budget j]
    refine sum_le_sum fun r _ => column start pt (nstep r j jk) ?_
    exact start.ge.trans (monoF pw (by omega) jk.le)
  · intro i hi' j hj h
    have ik := mem_range.mp hi'
    have jk := mem_range.mp hj
    have pos := h.trans_le (dominated i ik j jk)
    obtain ⟨r,_,hr⟩ : ∃ r ∈ range l, 0 < flow (F w l r) T i j := by
      by_contra! bad
      exact (not_le.mpr pos) (sum_nonpos bad)
    exact locate pl pa lo hi fit far ik jk hr
  · intro e he
    apply (crossing dominated he).trans
    unfold Q
    simp_rw [show ∀ i, (∑ j ∈ range (e+1), ∑ r ∈ range l, flow (F w l r) T i j) =
      ∑ r ∈ range l, ∑ j ∈ range (e+1), flow (F w l r) T i j from fun _ => sum_comm]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ range l, T :=
        sum_le_sum fun r _ => across start pt (by omega) (monoF pw (by omega) le_rfl)
      _ = _ := by simp [mul_comm]

end StripTransport

open Finset Real

namespace ArcTransfer

private lemma logtwo : 0 < log 2 := Real.log_pos (by norm_num)

private lemma alpha :
    15849/10000 ≤ log 3/log 2 ∧ log 3/log 2 ≤ 15850/10000 := by
  rw [le_div_iff₀ logtwo,div_le_iff₀ logtwo]
  constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_three_gt_d9,Real.log_three_lt_d9]

private lemma bands (a : ℕ → ℕ) (l : ℕ) (α : ℝ)
    (lo : 15849/10000 ≤ α) (hi : α ≤ 15850/10000) :
    let R := fun (i t : ℕ) => ∑ r ∈ range t, ((a (i - 1 - r) : ℝ) - α)
    let w := fun (i : ℕ) => if i < l then 3*α*l/4 else
      (3*α*l - min ((2-α)*l) ((range (l+1)).sup' (by simp) (fun j => R i l-R i j)))/4
    ∀ i, 10849/10000*l ≤ w i ∧ w i ≤ 6/5*l := by
  intro R w i
  have pl : 0 ≤ (l:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_right lo pl
  have k := mul_le_mul_of_nonneg_right hi pl
  unfold w
  split
  · constructor <;> linarith
  · let z := (range (l+1)).sup' (by simp) (fun j => R i l-R i j)
    have nn : 0 ≤ z := by
      simpa using le_sup' (f:=fun j => R i l-R i j) (mem_range.mpr (Nat.lt_succ_self l))
    have v := le_min (by linarith : (0:ℝ) ≤ (2-α)*l) nn
    constructor <;> linarith only [v,h,k,pl,min_le_left ((2-α)*l) z]

/-- A fractional choice on a finite row is dominated by a single admissible
choice. The latter can be fed to a bound uniform in the selector. -/
private lemma select {I S : Finset ℕ} (sub : S ⊆ I) {v : ℕ → ℝ}
    {p g score : ℕ → ℕ → ℝ} {ok : ℕ → ℕ → Prop} {B : ℝ}
    (size : ∀ i ∈ I, 0 < v i ∧ v i ≤ B)
    (nn : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ p i j)
    (row : ∀ i ∈ I, ∑ j ∈ I, p i j = if i ∈ S then v i else 0)
    (pos : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ g i j)
    (witness : ∀ i ∈ I, ∀ j ∈ I, 0 < p i j → ∃ k, ok i k ∧ g i j ≤ score i k) :
    ∃ k : ℕ → ℕ, (∀ i ∈ S, ok i (k i)) ∧
      ∑ i ∈ I, ∑ j ∈ I, p i j*g i j ≤ B*∑ i ∈ S, score i (k i) := by
  classical
  have best (i : ℕ) : ∃ k, (i ∈ S → ok i k) ∧ (i ∈ I →
      ∑ j ∈ I, p i j*g i j ≤ if i ∈ S then B*score i k else 0) := by
    by_cases h : i ∈ S
    · have hi := sub h
      have tot : 0 < ∑ j ∈ I, p i j := by rw [row i hi,ite_eq_left h]; exact (size i hi).1
      have a : (I.filter (fun j => 0 < p i j)).Nonempty := by
        by_contra no
        exact (not_le.mpr tot) (sum_nonpos fun j hj => le_of_not_gt fun gj =>
          no ⟨j,mem_filter.mpr ⟨hj,gj⟩⟩)
      obtain ⟨j,hj,m⟩ := exists_max_image _ (g i) a
      obtain ⟨hj,pj⟩ := mem_filter.mp hj
      obtain ⟨k,o,r⟩ := witness i hi j hj pj
      refine ⟨k,fun _ => o,fun _ => ?_⟩
      rw [ite_eq_left h]
      calc
        _ ≤ ∑ t ∈ I, p i t*score i k := by
          refine sum_le_sum fun t ht => ?_
          rcases (nn i hi t ht).eq_or_lt with e|e
          · rw [← e,zero_mul,zero_mul]
          exact mul_le_mul_of_nonneg_left ((m t (mem_filter.mpr ⟨ht,e⟩)).trans r) e.le
        _ ≤ _ := by
          rw [← sum_mul,row i hi,ite_eq_left h]
          exact mul_le_mul_of_nonneg_right (size i hi).2 ((pos i hi j hj).trans r)
    · refine ⟨0,by simp [h],fun hi => ?_⟩
      rw [ite_eq_right h]
      have z := (sum_eq_zero_iff_of_nonneg (nn i hi)).mp ((row i hi).trans (ite_eq_right h))
      exact le_of_eq (sum_eq_zero fun j hj => by rw [z j hj,zero_mul])
  choose k hk using best
  refine ⟨k,fun i hi => (hk i).1 hi,?_⟩
  rw [mul_sum,← show I.filter (fun i => i ∈ S) = S by ext i; simp; exact fun h => sub h,
    sum_filter]
  exact sum_le_sum (fun i hi => (hk i).2 hi)


private lemma reverse {i j m : ℕ} (f : ℕ → ℝ) (e : j+m=i) :
    ∑ r ∈ range m, f (i-1-r) = ∑ u ∈ Ico j i, f u := by
  rw [sum_Ico_eq_sum_range,show i-j=m by omega,← sum_range_reflect (fun u => f (j+u))]
  exact sum_congr rfl fun r h => congrArg f (by have := mem_range.mp h;omega)

private lemma drift {K i j m : ℕ} {x a : ℕ → ℕ}
    (xp : ∀ n < K, 0 < x n)
    (recurrence : ∀ n < K-1, 0 < a n ∧ 2 ^ a n * x (n+1) = 3 * x n + 1)
    (hi : i < K) (e : j+m=i) :
    log (x j)/log 2 - log (x i)/log 2 ≤
      ∑ r ∈ range m, ((a (i-1-r):ℝ)-log 3/log 2) := by
  let h := fun n => log (x n)/log 2
  have step (n : ℕ) (hn : n ∈ Ico j i) : h n - h (n+1) ≤ (a n:ℝ)-log 3/log 2 := by
    have nb := (mem_Ico.mp hn).2
    have x1 := xp n (by omega)
    have x2 := xp (n+1) (by omega)
    have step' := (recurrence n (by omega)).2
    have g := Real.log_le_log (by positivity : (0:ℝ)<3*x n)
      (by exact_mod_cast (show 3*x n ≤ 2 ^ a n * x (n+1) by omega) :
        (3:ℝ)*x n ≤ 2 ^ a n * x (n+1))
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow] at g
    unfold h
    rw [← sub_div,div_le_iff₀ logtwo,sub_mul,div_mul_cancel₀ _ logtwo.ne']
    linarith only [g]
  have u := sum_le_sum step
  simp_rw [← neg_sub (h (_+1)) (h _)] at u
  rw [sum_neg_distrib,sum_Ico_sub h (by omega),neg_sub] at u
  rw [reverse (fun n => (a n:ℝ)-log 3/log 2) e]
  exact u

private noncomputable def load (e : ℕ → ℝ) (i j : ℕ) := ∑ z ∈ Ico j i, e z

/-- Charge a path to each edge it crosses and exchange the three finite sums. -/
private lemma charge {K : ℕ} (p : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (T : ℝ) (nn : ∀ z ∈ range (K-1), 0 ≤ e z)
    (cut : ∀ z < K-1, (∑ i ∈ range K, ∑ j ∈ range K,
      if j ≤ z ∧ z < i then p i j else 0) ≤ T) :
    ∑ i ∈ range K, ∑ j ∈ range K, p i j*load e i j ≤ T*∑ z ∈ range (K-1), e z := by
  let c := fun i j z => (if j ≤ z ∧ z < i then p i j else 0)*e z
  have distribute (i : ℕ) (hi : i ∈ range K) :
      (∑ j ∈ range K, p i j*load e i j) =
      ∑ z ∈ range (K-1), ∑ j ∈ range K, c i j z := by
    rw [sum_comm (s:=range (K-1))]
    refine sum_congr rfl fun j _ => ?_
    have seg : Ico j i = (range (K-1)).filter (fun z => j ≤ z ∧ z < i) := by
      ext z
      simp only [mem_Ico,mem_filter,mem_range]
      have := mem_range.mp hi
      omega
    unfold load
    rw [seg,mul_sum,sum_filter]
    simp [c,ite_mul]
  rw [sum_congr rfl distribute,sum_comm,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have t := mul_le_mul_of_nonneg_right (cut z (mem_range.mp hz)) (nn z hz)
  simpa only [sum_mul,c] using t

private lemma missed {I : Finset ℕ} {v : ℕ → ℝ}
    {p : ℕ → ℕ → ℝ} {B : ℝ} {L : ℕ} (bp : 0 ≤ B)
    (size : ∀ i ∈ I, v i ≤ B)
    (row : ∀ i ∈ I, (∑ j ∈ I, p i j) = if L ≤ i then v i else 0) :
    (∑ i ∈ I, v i) - (∑ i ∈ I, ∑ j ∈ I, p i j) ≤ B*L := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ I, if i < L then B else 0 := by
      refine sum_le_sum fun i hi => ?_
      rw [row i hi]
      by_cases h : L ≤ i
      · simp [h,not_lt.mpr h]
      · simpa [h,not_le.mp h] using size i hi
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      have ss : I.filter (fun i => i < L) ⊆ range L :=
        fun i hi => mem_range.mpr (mem_filter.mp hi).2
      have b := card_le_card ss
      rw [card_range] at b
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) bp


/-- Censor paths which meet any marked edge. The loss is bounded by the
number of marked cuts times the uniform crossing bound. -/
private lemma censor {K : ℕ} {p : ℕ → ℕ → ℝ} (a : ℕ → ℕ)
    (T : ℝ) (nn : ∀ i ∈ range K, ∀ j ∈ range K, 0 ≤ p i j)
    (cut : ∀ z < K-1, (∑ i ∈ range K, ∑ j ∈ range K,
      if j ≤ z ∧ z < i then p i j else 0) ≤ T) :
    let e := fun z => ((a z - 2 : ℕ):ℝ)
    let p' := fun i j => if load e i j = 0 then p i j else 0
    (∑ i ∈ range K, ∑ j ∈ range K, p i j) - (∑ i ∈ range K, ∑ j ∈ range K, p' i j) ≤
      T * ((range (K-1)).filter fun z => 3 ≤ a z).card := by
  intro e p'
  let d := fun i => if 3 ≤ a i then (1:ℝ) else 0
  have price := charge (K:=K) p d T (by intros;unfold d;split <;> norm_num) cut
  have cost : ∑ z ∈ range (K-1), d z =
      (((range (K-1)).filter fun z => 3 ≤ a z).card:ℝ) := sum_boole _ _
  rw [cost] at price
  apply le_trans _ price
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have m := nn i hi j hj
  unfold p'
  split
  next h =>
    rw [sub_self]
    exact mul_nonneg m (sum_nonneg fun z _ => by unfold d;split <;> norm_num)
  next h =>
    rw [sub_zero]
    apply le_mul_of_one_le_right m
    obtain ⟨z,hz,ne⟩ := exists_ne_zero_of_sum_ne_zero h
    have high : 3 ≤ a z := by
      by_contra! w
      exact ne (by unfold e; rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero])
    have key := single_le_sum (f:=d) (fun n _ => by unfold d;split <;> norm_num) hz
    simpa only [load,d,ite_eq_left high] using key


/-- Pass from the total weight to a lower bound X and a uniform error B. -/
private lemma shrink {X Y A B x y : ℝ} (xp : 0 < X) (le : X ≤ Y)
    (b : 0 ≤ B) (ab : A ≤ B) (cost : Y*(2:ℝ)^(-A/Y) ≤ x) (cap : x ≤ y) :
    X*(2:ℝ)^(-B/X) ≤ y := by
  have yp := xp.trans_le le
  have m : A/Y ≤ B/X := (div_le_div_of_nonneg_right ab yp.le).trans
    (div_le_div_of_nonneg_left b xp le)
  rw [neg_div] at cost ⊢
  exact (mul_le_mul le (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg m)) (by positivity) yp.le).trans (cost.trans cap)

private lemma global_bound {K E N c L D T l Z V P U : ℝ}
    (kp : 0 < K) (ep : 0 ≤ E) (np : 0 ≤ N) (cp : 0 ≤ c)
    (dp : 0 < D) (tp : 0 ≤ T) (lp : 0 < l)
    (vl : D*l*K ≤ V) (miss : V-P ≤ 6/5*l*L)
    (cap : U ≤ 6/5*l*Z)
    (est : V*(2:ℝ)^(-(T*l*(16*E))/V) ≤ U+(1+c*N)*(V-P)) :
    K*(2:ℝ)^((-16)*T*E/(D*K)) ≤ 6/(5*D)*(Z+L*(1+c*N)) := by
  have b := shrink (by positivity : 0 < D*l*K) vl (by positivity : 0 ≤ T*l*(16*E))
    le_rfl est (add_le_add cap (mul_le_mul_of_nonneg_left miss (by positivity : 0 ≤ 1+c*N)))
  rw [show -(T*l*(16*E))/(D*l*K) = (-16)*T*E/(D*K) by field_simp] at b
  apply le_of_mul_le_mul_left _ (mul_pos dp lp)
  rw [← mul_assoc,← mul_assoc (D*l) (6/(5*D))]
  convert b using 1
  field_simp

private lemma sparse_bound {K c L D T l b Z V P U Q m M : ℝ}
    (cp : 0 ≤ c) (lp : 0 < l) (dp : 0 < D) (mp : 0 < m) (mM : m ≤ M)
    (m1 : 1 ≤ M) (L0 : 0 ≤ L) (tp : 0 ≤ T) (bp : 0 ≤ b)
    (vl : D*l*K ≤ V) (miss : V-P ≤ 6/5*l*L+T*l*b)
    (q : Q = K-(6/5*L+T*b)/D)
    (cap : U ≤ 6/5*l*Z)
    (jensen : P*(2:ℝ)^(-(0+c*(log M/log 2)*(V-P))/P) ≤ U)
    (direct : P ≤ U*(M/m)^c) :
    Q ≤ 6/(5*D)*Z*(M/m)^c ∧
      (0 < Q → Q*(2:ℝ)^(-c*(log M/log 2)*(K-Q)/Q) ≤ 6/(5*D)*Z) := by
  have posM := mp.trans_le mM
  have eq : D*l*(K-Q) = 6/5*l*L+T*l*b := by rw [q];field_simp;ring
  have low : D*l*Q ≤ P := by linarith only [eq,vl,miss]
  have fact : D*l*(6/(5*D)*Z) = 6/5*l*Z := by field_simp
  refine ⟨?_,fun qp => ?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos dp lp)
    rw [← mul_assoc,fact]
    exact low.trans (direct.trans (mul_le_mul_of_nonneg_right cap (by positivity)))
  · have posN : 0 ≤ log M/log 2 := by
      exact div_nonneg (Real.log_nonneg m1) logtwo.le
    have bnd : 0 ≤ K-Q := by
      rw [q,sub_sub_cancel]
      positivity
    have comp := mul_le_mul_of_nonneg_left (miss.trans_eq eq.symm)
      (show 0 ≤ c*(log M/log 2) by positivity)
    rw [zero_add] at jensen
    have t := shrink (by positivity : 0 < D*l*Q) low (by positivity) comp jensen cap
    rw [show -(c*(log M/log 2)*(D*l*(K-Q)))/(D*l*Q) =
      -c*(log M/log 2)*(K-Q)/Q by field_simp] at t
    apply le_of_mul_le_mul_left _ (mul_pos dp lp)
    rw [← mul_assoc,fact]
    exact t


private lemma gain {c x y z t : ℝ} (hc : 0 ≤ c) (px : 0 < x) (py : 0 < y)
    (pz : 0 < z) (pt : 0 < t) (h1 : x ≤ y) (h2 : z ≤ t) :
    1 ≤ (2:ℝ)^(c*(log y/log 2 - log z/log 2)) * (t/x)^c := by
  have p : 0 < y/z := by positivity
  have h : 1 ≤ y/z*(t/x) := by
    rw [div_mul_div_comm,one_le_div (by positivity),mul_comm z]
    exact mul_le_mul h1 h2 pz.le py.le
  have a : log y/log 2 - log z/log 2 = Real.logb 2 (y/z) := by
    rw [← sub_div,Real.logb,Real.log_div py.ne' pz.ne']
  rw [a,mul_comm c,Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) p,← Real.mul_rpow p.le (by positivity)]
  exact Real.one_le_rpow h hc

private def Jensen : Prop :=
  ∀ (I S : Finset ℕ) (v h : ℕ → ℝ) (p D : ℕ → ℕ → ℝ) (N c B : ℝ),
    S ⊆ I → 0 ≤ N → 0 ≤ c → 0 ≤ B →
    (∀ i ∈ I, 0 ≤ v i ∧ 0 ≤ h i ∧ h i ≤ N ∧ (i ∉ S → h i = N)) →
    (∀ i ∈ I, ∀ j ∈ I, 0 ≤ p i j) →
    (∀ i ∈ I, (∑ j ∈ I, p i j) ≤ (if i ∈ S then v i else 0)) →
    (∀ j ∈ I, (∑ i ∈ I, p i j) ≤ v j) →
    (∑ i ∈ I, ∑ j ∈ I, p i j * D i j) ≤ B →
    let T := ∑ i ∈ S, v i
    let P := ∑ i ∈ I, ∑ j ∈ I, p i j
    let U := ∑ i ∈ I, ∑ j ∈ I, p i j * (2 : ℝ) ^ (c * (h j - h i) - D i j)
    P * (2 : ℝ) ^ (-(B + c * N * (T - P)) / P) ≤ U ∧
      T * (2 : ℝ) ^ (-B / T) ≤ U + (1 + c * N) * (T - P)

private lemma both (js : Jensen) {K L l m M : ℕ} {T D c Z : ℝ}
    {x a : ℕ → ℕ} {v : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (pk : 0 < K) (pl : 0 < l) (pm : 0 < m) (pt : 0 ≤ T)
    (pd : 0 < D) (pc : 0 ≤ c)
    (values : ∀ i < K, m ≤ x i ∧ x i ≤ M)
    (size : ∀ i ∈ range K, 0 < v i ∧ v i ≤ 6/5*l)
    (vl : D*l*K ≤ ∑ i ∈ range K, v i)
    (nn : ∀ i ∈ range K, ∀ j ∈ range K, 0 ≤ p i j)
    (row : ∀ i ∈ range K, (∑ j ∈ range K, p i j) = if L ≤ i then v i else 0)
    (col : ∀ j ∈ range K, (∑ i ∈ range K, p i j) ≤ v j)
    (cut : ∀ z < K-1, (∑ i ∈ range K, ∑ j ∈ range K,
      if j ≤ z ∧ z < i then p i j else 0) ≤ T*l) :
    let e := fun i => ((a i-2:ℕ):ℝ)
    let h := fun i => log (x i)/log 2
    let N := log M/log 2
    let E := ∑ i ∈ range (K-1), (a i - 2)
    let b := ((range (K-1)).filter fun i => 3 ≤ a i).card
    let Q := (K:ℝ)-(6/5*L+T*b)/D
    (∑ i ∈ range K, ∑ j ∈ range K, p i j*(2:ℝ)^(c*(h j-h i)-16*load e i j)) ≤
      6/5*l*Z →
      (K:ℝ)* (2:ℝ)^((-16)*T*E/(D*K)) ≤ 6/(5*D)*(Z+L*(1+c*N)) ∧
      Q ≤ 6/(5*D)*Z*((M:ℝ)/m)^c ∧
      (0 < Q → Q*(2:ℝ)^(-c*N*((K:ℝ)-Q)/Q) ≤ 6/(5*D)*Z) := by
  intro e h N E b Q cap
  let I := range K
  have mM := (values 0 pk).1.trans (values 0 pk).2
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast pm.trans_le mM
  have pn : 0 ≤ N := div_nonneg (Real.log_nonneg m1) logtwo.le
  have bounded (i) (hi : i ∈ I) :
      0 ≤ v i ∧ 0 ≤ h i ∧ h i ≤ N ∧ (i ∉ I → h i = N) := by
    obtain ⟨a1,a2⟩ := values i (mem_range.mp hi)
    exact ⟨(size i hi).1.le,div_nonneg (Real.log_natCast_nonneg _) logtwo.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast pm.trans_le a1)
        (by exact_mod_cast a2)) logtwo.le,fun he => (he hi).elim⟩
  have rows (i) (hi : i ∈ I) : (∑ j ∈ I, p i j) ≤ if i ∈ I then v i else 0 := by
    rw [ite_eq_left hi,row i hi]
    split
    · exact le_rfl
    · exact (size i hi).1.le
  have init := missed (by positivity : 0 ≤ (6:ℝ)/5*l) (fun i hi => (size i hi).2) row
  constructor
  · have cost := charge p e (T*l) (by intros;unfold e;positivity) cut
    have total : ∑ i ∈ range (K-1), e i = (E:ℝ) := by simp [E,e]
    rw [total] at cost
    have paid : (∑ i ∈ I, ∑ j ∈ I, p i j * (16*load e i j)) ≤ T*l*(16*E) := by
      rw [mul_left_comm]
      apply le_trans _ (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 16))
      simp only [I,mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => le_of_eq (mul_left_comm _ _ _)
    have g := (js I I v h p (fun i j => 16*load e i j) N c _ (Subset.refl _)
      pn pc (by positivity) bounded nn rows col paid).2
    exact global_bound (by exact_mod_cast pk) (by positivity) pn pc pd pt (by positivity) vl init cap g
  · let p' := fun i j => if load e i j = 0 then p i j else 0
    have c1 (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 0 ≤ p' i j ∧ p' i j ≤ p i j := by
      have hh := nn i hi j hj
      unfold p'
      split <;> simp [hh]
    have loss := censor a (T*l) nn cut
    have n2 (i) (hi : i ∈ I) (j) (hj : j ∈ I) := (c1 i hi j hj).1
    have good := (js I I v h p' (fun _ _ => 0) N c 0 (Subset.refl _) pn pc le_rfl bounded n2
      (fun i hi => (sum_le_sum (fun j hj => (c1 i hi j hj).2)).trans (rows i hi))
      (fun j hj => (sum_le_sum (fun i hi => (c1 i hi j hj).2)).trans (col j hj))
      (by simp)).1
    let g := fun i j => (2:ℝ)^(c*(h j-h i))
    let P := ∑ i ∈ I, ∑ j ∈ I, p' i j
    let U := ∑ i ∈ I, ∑ j ∈ I, p' i j*g i j
    have direct : P ≤ U*((M:ℝ)/m)^c := by
      unfold P U
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      rw [mul_assoc]
      obtain ⟨lo,_⟩ := values j (mem_range.mp hj)
      obtain ⟨lo',up'⟩ := values i (mem_range.mp hi)
      exact le_mul_of_one_le_right (n2 i hi j hj) (gain pc (by positivity)
        (by exact_mod_cast pm.trans_le lo) (by exact_mod_cast pm.trans_le lo')
        (by exact_mod_cast pm.trans_le mM) (by exact_mod_cast lo) (by exact_mod_cast up'))
    have cap' : U ≤ 6/5*l*Z := by
      apply le_trans _ cap
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases z : load e i j = 0
      · simp [p',z,g]
      · simp only [p',ite_eq_right z,zero_mul]
        exact mul_nonneg (nn i hi j hj) (by positivity)
    have misses : (∑ i ∈ I, v i) - P ≤ 6/5*l*L+T*l*b := by
      change (∑ i ∈ I, ∑ j ∈ I, p i j) - P ≤ T*l*b at loss
      unfold I at *
      linarith only [loss,init]
    simp only [sub_zero] at good
    exact sparse_bound pc (by positivity) pd (by positivity) (by exact_mod_cast mM) m1
      (by positivity) pt (by positivity) vl misses rfl cap' good direct

end ArcTransfer

private theorem stripPlan : (by
  classical
  exact (∀ (K l : ℕ) (N : ℝ) (w : ℕ → ℝ),
    0 < l → 10000000 * (l : ℝ) ≤ N →
    (∀ i < K, (10849 : ℝ) / 10000 * l ≤ w i ∧ w i ≤ (6 : ℝ) / 5 * l) →
    let L := ⌊(922 : ℝ) / 1000 * N⌋₊;
    let T := N + 6 * l;
    let I := Finset.range K;
    ∃ p : ℕ → ℕ → ℝ,
      (∀ i ∈ I, ∀ j ∈ I, 0 ≤ p i j) ∧
      (∀ i ∈ I, (∑ j ∈ I, p i j) = if L ≤ i then w i else 0) ∧
      (∀ j ∈ I, (∑ i ∈ I, p i j) ≤ w j) ∧
      (∀ i ∈ I, ∀ j ∈ I, 0 < p i j →
        ∃ k : ℕ, j + k * l = i ∧ k * l ≤ L ∧
          (∑ r ∈ Finset.range k, w (i - r * l)) ∈ Set.Icc (N + 4 * l) (N + 8 * l)) ∧
      (∀ e < K - 1, (∑ i ∈ I, ∑ j ∈ I, if j ≤ e ∧ e < i then p i j else 0) ≤ T * l))) := by
  classical
  intro K l N w pl big hw L T I
  have lp : (1:ℝ) ≤ l := by exact_mod_cast pl
  have r := Nat.lt_floor_add_one ((922:ℝ)/1000*N)
  change (922:ℝ)/1000*N < L+1 at r
  have fit : T + (6:ℝ)/5*l ≤ (10849:ℝ)/10000*((L:ℝ)-l) := by unfold T;linarith
  have far : (6:ℝ)/5*l < T := by unfold T;linarith
  obtain ⟨p,nn,row,col,arc,cut⟩ := StripTransport.construct pl (by norm_num : (0:ℝ)<10849/10000)
    (by norm_num : (0:ℝ)≤6/5) (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2) fit far
  refine ⟨p,nn,row,col,?_,cut⟩
  intro i hi j hj pos
  obtain ⟨k,a,b,u,v⟩ := arc i hi j hj pos
  refine ⟨k,a,b,?_,?_⟩
  · exact le_trans (by unfold T;linarith) u
  · exact le_trans v (by unfold T;linarith)

open Finset Real

namespace ShellBudget

private lemma log2 : 0 < log 2 := Real.log_pos (by norm_num)

private lemma alpha :
    15849/10000 ≤ log 3/log 2 ∧ log 3/log 2 ≤ 15850/10000 := by
  rw [le_div_iff₀ log2,div_le_iff₀ log2]
  constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_three_gt_d9,Real.log_three_lt_d9]

private lemma slack {M N : ℝ} (p : 0 < M) (h : N = log M/log 2) (big : 10000000 ≤ N) :
    N^2 ≤ M^(49284/100000 : ℝ) := by
  let x := log M*(49284/100000)/3
  have a : N/10 ≤ x := by
    have e := (eq_div_iff log2.ne').mp h
    unfold x
    rw [← e]
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith : 0 ≤ N),
      show 0 ≤ N by linarith]
  rw [Real.rpow_def_of_pos p,show log M * (49284/100000) = (↑(3:ℕ):ℝ)*x by unfold x;push_cast;ring,
    Real.exp_nat_mul]
  calc
    _ ≤ (N/10)^3 := by
      nlinarith only [mul_nonneg (sq_nonneg N) (show 0 ≤ N-1000 by linarith)]
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (by linarith only [a,Real.add_one_le_exp x]) _

private lemma avg {M s j t K : ℕ} {N : ℝ} (kp : 0 < K)
    (p : 0 < M) (jp : 0 < j) (tp : 0 < t) (tm : t ≤ M)
    (h : N = log M/log 2) (big : 10000000 ≤ N) (long : 10000*N < K)
    (prod : (2^s*j)^3 ≤ (3^(K-1)*t)^3*(M+2)) :
    1+(s:ℝ) ≤ (log 3/log 2+1/1000)*K := by
  have cmp := Real.log_le_log (by positivity : (0:ℝ) < (2^s*j)^3)
    (by exact_mod_cast prod : ((2:ℝ)^s*j)^3 ≤ (3^(K-1)*t)^3*((M:ℝ)+2))
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at cmp
  rw [Nat.cast_sub kp,Nat.cast_one] at cmp
  push_cast at cmp
  have lim := Real.log_le_log (by positivity : (0:ℝ)<M+2)
    (show (M:ℝ)+2 ≤ 3*M by linarith [show (1:ℝ) ≤ M by exact_mod_cast p])
  rw [Real.log_mul (by norm_num) (by positivity)] at lim
  have mid := Real.log_le_log (by positivity : (0:ℝ) < t) (show (t:ℝ) ≤ M by exact_mod_cast tm)
  have n := (eq_div_iff log2.ne').mp h
  have len := mul_le_mul_of_nonneg_right long.le log2.le
  apply le_of_mul_le_mul_right _ log2
  rw [mul_right_comm _ (K:ℝ),add_mul (log 3/log 2),div_mul_cancel₀ _ log2.ne']
  linarith only [cmp,Real.log_natCast_nonneg j,mid,lim,n,len,Real.log_two_lt_d9,
    Real.log_three_gt_d9, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show (0:ℝ) ≤ N by linarith),big]

/-- Every earlier term participates in at most l backward windows. -/
private lemma windows (K l : ℕ) (g : ℕ → ℝ) (pos : ∀ i < K-1, 0 ≤ g i) :
    ∑ i ∈ range K, (if i < l then 0 else ∑ r ∈ range l, g (i-1-r)) ≤
      (l:ℝ)*∑ i ∈ range (K-1), g i := by
  rw [sum_ite,sum_const_zero,zero_add,sum_comm]
  calc
    _ ≤ ∑ _ ∈ range l, ∑ i ∈ range (K-1), g i := by
      refine sum_le_sum fun r hr => ?_
      have rl := mem_range.mp hr
      apply sum_le_sum_of_injOn (fun i => i-1-r)
      · intro i hi j hj he
        have ai := (mem_filter.mp hi).2
        have aj := (mem_filter.mp hj).2
        dsimp at he
        omega
      · intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        have a := mem_range.mp (mem_filter.mp hj).1
        have h := (mem_filter.mp hj).2
        exact mem_range.mpr (by omega)
      · exact fun _ _ => le_rfl
      · exact fun a ha _ => pos a (mem_range.mp ha)
    _ = _ := by simp


private lemma reserve (K l : ℕ) (a : ℕ → ℕ) (α : ℝ)
    (kp : 0 < K) (pl : 0 < l) (lo : 15849/10000 ≤ α) (hi : α ≤ 15850/10000)
    (nz : ∀ i < K-1, 0 < a i) (budget : 1+(∑ i ∈ range (K-1), (a i:ℝ)) ≤ (α+1/1000)*K) :
    let R := fun i t => ∑ r ∈ range t, ((a (i-1-r):ℝ)-α)
    let w := fun i => if i < l then 3*α*l/4 else
      (3*α*l-min ((2-α)*l) ((range (l+1)).sup' (by simp) (fun j => R i l-R i j)))/4
    let E := ∑ i ∈ range (K-1), (a i-2)
    let d : ℝ := if 1000*E ≤ K then 887/1000 else 888/1000
    let D := (∑ i ∈ range K, w i) / ((l:ℝ)*K)
    100*E ≤ K → 1+6/10000000 ≤ d*D := by
  intro R w E d D small
  let g := fun i => 4151/10000*((a i:ℝ)-1)+585/1000*((a i-2:ℕ):ℝ)
  have gp (i) (hi : i < K-1) : 0 ≤ g i := by
    unfold g
    have h : (1:ℝ) ≤ a i := by exact_mod_cast nz i hi
    positivity
  have major (i) (h : i < K-1) : (a i:ℝ)-α ≤ g i := by
    have p := nz i h
    unfold g
    rcases lt_or_ge (a i) 2 with u|u
    · rw [show a i = 1 by omega]
      norm_num
      linarith
    rw [Nat.cast_sub u,Nat.cast_ofNat]
    linarith [show (2:ℝ) ≤ a i by exact_mod_cast u]
  have error (i) (hi : i < K) (il : l ≤ i) (j) (hj : j ∈ range (l+1)) :
      R i l-R i j ≤ ∑ r ∈ range l, g (i-1-r) := by
    have u := mem_range.mp hj
    unfold R
    rw [← sum_Ico_eq_sub _ (by omega)]
    have inc : Ico j l ⊆ range l := fun r m => mem_range.mpr (mem_Ico.mp m).2
    exact (sum_le_sum fun r m => major (i-1-r) (by have := (mem_Ico.mp m).2;omega)).trans
      (sum_le_sum_of_subset_of_nonneg inc fun r hr _ => gp _ (by have := mem_range.mp hr;omega))
  have each (i) (hi : i ∈ range K) : 3*α*l-4*w i ≤
      (if i < l then 0 else ∑ r ∈ range l, g (i-1-r)) := by
    unfold w
    split
    · linarith
    next ne =>
      have est := Finset.sup'_le (s:=range (l+1)) (by simp) (fun j => R i l-R i j)
        (error i (mem_range.mp hi) (le_of_not_gt ne))
      linarith only [(min_le_right ((2-α)*l) _).trans est]
  have total := (sum_le_sum each).trans (windows K l g gp)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at total
  have cap : ∑ i ∈ range (K-1), g i ≤ 4151/10000*(586/1000*K)+585/1000*E := by
    unfold g E
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,Nat.cast_sub kp,Nat.cast_one,Nat.cast_sum]
    linarith only [budget,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) K)]
  have plk : 0 < (l:ℝ)*K := by positivity
  have s : (100:ℝ)*E ≤ K := by exact_mod_cast small
  apply le_of_mul_le_mul_right _ plk
  rw [mul_assoc d,show D*((l:ℝ)*K) = ∑ i ∈ range K, w i from div_mul_cancel₀ _ plk.ne']
  have t := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) l)
  have u := mul_le_mul_of_nonneg_left lo plk.le
  unfold d
  split
  next h =>
    have e : (1000:ℝ)*E ≤ K := by exact_mod_cast h
    linarith only [t,total,u,plk,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) l)]
  next h =>
    linarith only [t,total,u,plk,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) l)]


private lemma exponent : log (33/25)/log 2 ≤ 401/1000 := by
  rw [div_le_iff₀ log2]
  have a : (33/25:ℝ)^202 ≤ 2^81 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (show (33:ℕ)^202 ≤ 2^81*25^202 by decide)
  have w := Real.log_le_log (by positivity) a
  rw [Real.log_pow,Real.log_pow] at w
  push_cast at w
  linarith only [w,log2]

end ShellBudget

namespace ShellBudget

/-- A single comparison absorbs even the smallest usable fraction of the
path. Keeping 10 bits for this fraction avoids rounding any power of K. -/
private lemma exclude {K M N Y C q t : ℝ} (kp : 0 < K) (mp : 0 < M) (cp : 0 < C)
    (h : log M = N*log 2) (g : log K = Y*log 2) (hq : q = 49284/100000)
    (big : 10000000 ≤ N) (n : N ≤ 2*Y) (tiny : 2*(C+1) < K^(1/100000:ℝ))
    (small : t ≤ 14307/1000000*Y) :
    2*(C+1)*M^q*(2:ℝ)^t < K/1024 := by
  have a := Real.log_lt_log (by positivity) tiny
  rw [Real.log_rpow kp,g] at a
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow mp, Real.log_rpow (by norm_num), Real.log_div kp.ne' (by norm_num),
    show (1024:ℝ) = 2^10 by norm_num, Real.log_pow, h, g, hq]
  push_cast
  linarith only [a, mul_le_mul_of_nonneg_right small log2.le,
    mul_le_mul_of_nonneg_right big log2.le,mul_le_mul_of_nonneg_right n log2.le,log2]

private lemma units {M K N Y : ℝ} (mp : 0 < M) (sq : M ≤ K^2)
    (h : log M = N*log 2) (g : log K = Y*log 2) : N ≤ 2*Y := by
  have n := Real.log_le_log mp sq
  rw [Real.log_pow,h,g] at n
  push_cast at n
  exact le_of_mul_le_mul_right (by linarith only [n]) log2

private lemma penalty {l N K D E Y : ℝ}
    (dp : 0 < D) (kp : 0 < K) (ep : 0 ≤ E) (np : 0 < N)
    (size : 10000000*l ≤ N) (n : N ≤ 2*Y) (few : 1984*E ≤ K)
    (budget : 1+6/10000000 ≤ 887/1000*D) :
    16*(N+6*l)*E/(D*K) ≤ 14307/1000000*Y := by
  rw [div_le_iff₀ (by positivity)]
  have a : N+6*l ≤ 887/1000*D*(2*Y) := by
    linarith only [size,mul_le_mul_of_nonneg_right budget np.le,
      mul_le_mul_of_nonneg_left n dp.le]
  have y : 0 ≤ Y := by linarith
  linarith only [mul_le_mul_of_nonneg_right a ep,
    mul_le_mul_of_nonneg_left few (mul_nonneg dp.le y),
    mul_nonneg (mul_nonneg dp.le y) kp.le]

private lemma tail {K Y N b D l L : ℝ}
    (kp : 0 < K) (np : 0 < N) (bp : 0 ≤ b)
    (h : N ≤ 2*Y) (size : 10000000*l ≤ N)
    (hL : L ≤ 922/1000*N) (long : 100000*N < K)
    (weight : 1+6/10000000 < 887/1000*D) :
    (6/5*L+(N+6*l)*b)/D ≤ K/50000+1774/1000*(b*Y) := by
  have one : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  rw [div_le_iff₀ dp]
  have u : N + 6*l ≤ 1774/1000*D*Y := by
    linarith only [size,mul_le_mul_of_nonneg_right weight.le np.le,
      mul_le_mul_of_nonneg_left h dp.le]
  linarith only [np,long,hL,mul_le_mul_of_nonneg_right one kp.le,
    mul_le_mul_of_nonneg_right u bp]

private lemma absorb {A Z X t : ℝ}
    (more : Z ≤ X) (est : A*(2:ℝ)^(-t) ≤ Z) : A ≤ X*(2:ℝ)^t := by
  rw [Real.rpow_neg (by norm_num),←div_eq_mul_inv] at est
  exact (div_le_iff₀ (by positivity)).mp (est.trans more)

private lemma charged {K Q Y c N : ℝ}
    (kp : 0 < K) (np : 0 < N) (h : N ≤ 2*Y)
    (cpos : 0 ≤ c) (cc : c ≤ 401/1000)
    (better : 983/1000*K ≤ Q) :
    c*N*(K-Q)/Q ≤ 14307/1000000*Y := by
  have qp : 0 < Q := by linarith
  have yp : 0 ≤ Y := by linarith
  rw [div_le_iff₀ qp]
  have s : c*N ≤ 802/1000*Y := by
    linarith only [h,mul_le_mul_of_nonneg_right cc np.le]
  linarith only [mul_le_mul_of_nonneg_left better (mul_nonneg cpos np.le),
    mul_le_mul_of_nonneg_right s kp.le,mul_le_mul_of_nonneg_left better yp,
    mul_nonneg yp kp.le]

private lemma collar {K m M c Y : ℝ} (mp : 0 < M) (p : 0 < m)
    (kp : 0 < K) (le : m ≤ M) (lg : log K = Y*log 2) (yp : 0 ≤ Y)
    (cc : c ≤ 401/1000) (rule : M^200 ≤ m^200*K^7) :
    (M/m)^c ≤ (2:ℝ)^(14307/1000000*Y) := by
  have d := Real.log_le_log (by positivity) rule
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,lg] at d
  push_cast at d
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_rpow (by norm_num),Real.log_div mp.ne' p.ne']
  linarith only [d,mul_le_mul_of_nonneg_right cc (sub_nonneg.mpr (Real.log_le_log p le)),
    mul_nonneg yp log2.le]
end ShellBudget

private theorem shiftBound : (by
  classical
  exact (let arc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      0 < K ∧ Set.InjOn x (Set.Iio K) ∧ (∀ i < K, x i % 2 = 1) ∧
      (∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i+1) = 3 * x i + 1);
    let lg := fun z : ℝ => Real.log z / Real.log 2;
    let α := lg 3;
    let c := lg (33 / 25);
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
    let M := (Finset.range K).sup x;
    let E := ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b := ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    let N := lg M;
    let l := ⌊N / 10000000⌋₊;
    let L := ⌊(922 : ℝ) / 1000 * N⌋₊;
    let R := fun (a : ℕ → ℕ) (i t : ℕ) =>
      ∑ r ∈ Finset.range t, ((a (i - 1 - r) : ℝ) - α);
    let w := fun (a : ℕ → ℕ) (i : ℕ) =>
      if i < l then 3 * α * l / 4 else
        (3 * α * l - min ((2 - α) * l)
          ((Finset.range (l+1)).sup' (by simp) (fun j => R a i l - R a i j))) / 4;
    let ok := fun (a : ℕ → ℕ) (i k : ℕ) =>
      k * l ≤ i ∧ (∑ r ∈ Finset.range k, w a (i - r * l)) ∈ Set.Icc (N + 4 * l) (N + 8 * l);
    let cost := fun (a : ℕ → ℕ) (i k : ℕ) =>
      ∑ r ∈ Finset.range (k * l), (a (i - 1 - r) - 2);
    let score := fun (a : ℕ → ℕ) (i k : ℕ) =>
      (2 : ℝ) ^ (c * R a i (k * l) - 16 * (cost a i k : ℝ));
    let cap := fun (Z : ℝ) =>
      ∀ k : ℕ → ℕ, (∀ i ∈ Finset.Ico L K, ok a i (k i)) →
        (∑ i ∈ Finset.Ico L K, score a i (k i)) ≤ Z;
    0 < l → ∀ (m : ℕ) (Z D : ℝ), 0 < m → (∀ i < K, m ≤ x i) →
    0 ≤ Z → cap Z → 0 < D → D * l * K ≤ ∑ i ∈ Finset.range K, w a i →
    let T := N + 6 * l;
    let Q := (K : ℝ) - (6 / 5 * (L : ℝ) + T * b) / D;
    (K : ℝ) * (2 : ℝ) ^ ((-16 : ℝ) * T * E / (D * K)) ≤
        6 / (5 * D) * (Z + L * (1 + c * N)) ∧
      Q ≤ 6 / (5 * D) * Z * ((M : ℝ) / m) ^ c ∧
      (0 < Q → Q * (2 : ℝ) ^ (-c * N * (K - Q) / Q) ≤ 6 / (5 * D) * Z))) := by
  classical
  intro arc lg α c K x a path M E b N l L R w ok cost score cap pl m Z D pm lower _pc cp pd hv T Q
  have pk := path.1
  have xp (i) (hi : i < K) := pm.trans_le (lower i hi)
  have mM (i) (hi : i < K) : x i ≤ M := Finset.le_sup (f:=x) (mem_range.mpr hi)
  have plog := ArcTransfer.logtwo
  have pc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) plog.le
  have pn : 0 ≤ N := div_nonneg (Real.log_natCast_nonneg _) plog.le
  have pT : 0 ≤ T := by unfold T; positivity
  have bound : (10000000:ℝ)*l ≤ N := by
    have h := Nat.floor_le (show 0 ≤ N/10000000 by positivity)
    change (l:ℝ) ≤ N/10000000 at h
    linarith
  have band (i : ℕ) : (10849:ℝ)/10000*l ≤ w a i ∧ w a i ≤ (6:ℝ)/5*l :=
    ArcTransfer.bands a l α ArcTransfer.alpha.1 ArcTransfer.alpha.2 i
  obtain ⟨p,nn,row,col,supp,cut⟩ :=
    stripPlan K l N (w a) pl bound (fun i _ => band i)
  let I := range K
  let S := Ico L K
  let v := w a
  let e := fun z => ((a z-2:ℕ):ℝ)
  let h := fun i => lg (x i)
  let g := fun i j => (2:ℝ)^(c*(h j-h i) - 16*ArcTransfer.load e i j)
  have size (i) (_hi : i ∈ I) : 0 < v i ∧ v i ≤ (6:ℝ)/5*l :=
    ⟨lt_of_lt_of_le (by positivity) (band i).1,(band i).2⟩
  have rows (i) (hi : i ∈ I) : ∑ j ∈ I, p i j = if i ∈ S then v i else 0 := by
    have e' : i ∈ S ↔ L ≤ i := by simp [S,mem_range.mp hi]
    simp only [e']
    exact row i hi
  have wit (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hp : 0 < p i j) :
      ∃ k, ok a i k ∧ g i j ≤ score a i k := by
    obtain ⟨k,eq,_,wgt⟩ := supp i hi j hj hp
    refine ⟨k,⟨by omega,wgt⟩,Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_⟩
    have rise : h j-h i ≤ R a i (k*l) :=
      ArcTransfer.drift xp path.2.2.2 (mem_range.mp hi) eq
    have calcCost : (cost a i k:ℝ) = ArcTransfer.load e i j := by
      unfold cost
      rw [Nat.cast_sum]
      exact ArcTransfer.reverse e eq
    rw [calcCost]
    exact sub_le_sub (mul_le_mul_of_nonneg_left rise pc) le_rfl
  obtain ⟨k,adm,price⟩ := ArcTransfer.select
    (show S ⊆ I from fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
    size nn rows (fun i _ j _ => by unfold g; positivity : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ g i j) wit
  have final := price.trans (mul_le_mul_of_nonneg_left (cp k adm) (by positivity))
  exact ArcTransfer.both (a:=a) Conjectures.Collatz.ShellCensoredJensen pk pl pm pT pd pc
    (fun i hi => ⟨lower i hi,mM i hi⟩) size hv nn row col cut final

theorem Conjectures.Collatz.ShellSquare : (by
  classical
  exact (let arc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      0 < K ∧ Set.InjOn x (Set.Iio K) ∧ (∀ i < K, x i % 2 = 1) ∧
      (∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i+1) = 3 * x i + 1);
    let lg := fun z : ℝ => Real.log z / Real.log 2;
    let α := lg 3;
    let c := lg (33 / 25);
    let q : ℝ := 49284 / 100000;
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
    let M := (Finset.range K).sup x;
    let E := ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b := ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    let N := lg M;
    let l := ⌊N / 10000000⌋₊;
    let L := ⌊(922 : ℝ) / 1000 * N⌋₊;
    let R := fun (a : ℕ → ℕ) (i t : ℕ) =>
      ∑ r ∈ Finset.range t, ((a (i - 1 - r) : ℝ) - α);
    let w := fun (a : ℕ → ℕ) (i : ℕ) =>
      if i < l then 3 * α * l / 4 else
        (3 * α * l - min ((2 - α) * l)
          ((Finset.range (l+1)).sup' (by simp) (fun j => R a i l - R a i j))) / 4;
    let ok := fun (a : ℕ → ℕ) (i k : ℕ) =>
      k * l ≤ i ∧ (∑ r ∈ Finset.range k, w a (i - r * l)) ∈ Set.Icc (N + 4 * l) (N + 8 * l);
    let cost := fun (a : ℕ → ℕ) (i k : ℕ) =>
      ∑ r ∈ Finset.range (k * l), (a (i - 1 - r) - 2);
    let score := fun (a : ℕ → ℕ) (i k : ℕ) =>
      (2 : ℝ) ^ (c * R a i (k * l) - 16 * (cost a i k : ℝ));
    let cap := fun (Z : ℝ) =>
      ∀ k : ℕ → ℕ, (∀ i ∈ Finset.Ico L K, ok a i (k i)) →
        (∑ i ∈ Finset.Ico L K, score a i (k i)) ≤ Z;
    10000000 ≤ N → ∀ C : ℝ, 0 < C → cap (C * (M : ℝ) ^ q) →
    M ≤ K ^ 2 → 2 * (C + 1) < (K : ℝ) ^ ((1 : ℝ) / 100000) →
    K < 1984 * E ∧ (9 : ℝ) / 1000 * K < b * lg K ∧
      (∀ m : ℕ, 0 < m → (∀ i < K, m ≤ x i) → M ^ 200 ≤ m ^ 200 * K ^ 7 →
        (563 : ℝ) / 1000 * K < b * lg K))) := by
  classical
  intro arc lg α c q K x a path M E b N l L R w ok cost score cap big C cp bound
  have kp := path.1
  have xp (i) (hi : i < K) : 0 < x i := by have := path.2.2.1 i hi;omega
  have mx (i) (hi : i < K) : x i ≤ M := le_sup (f:=x) (mem_range.mpr hi)
  have m1 := (xp 0 kp).trans_le (mx 0 kp)
  have mp : (0:ℝ) < M := by positivity
  have mn : (1:ℝ) ≤ M := by exact_mod_cast m1
  have np : 0 < N := by linarith
  have lp : 0 < l := Nat.floor_pos.mpr ((one_le_div (by norm_num)).mpr big)
  have size : 10000000*(l:ℝ) ≤ N := by
    have h := Nat.floor_le (show 0 ≤ N/10000000 by positivity)
    exact (by linarith only [show (l:ℝ) ≤ N/10000000 from h])
  have Lmax : (L:ℝ) ≤ 922/1000*N := Nat.floor_le (by positivity)
  have avg (long : 10000*N < K) :
      1+(∑ i ∈ range (K-1), (a i:ℝ)) ≤ (α+1/1000)*K := by
    rw [← Nat.cast_sum]
    exact ShellBudget.avg kp m1 (xp _ (by omega)) (xp 0 kp) (mx 0 kp) rfl big long
      (Conjectures.Collatz.ShellProductDrift K x a path)
  let D := (∑ i ∈ range K, w a i)/((l:ℝ)*K)
  have pay : D*l*K ≤ ∑ i ∈ range K, w a i := by
    rw [mul_assoc]
    exact le_of_eq (div_mul_cancel₀ _ (by positivity))
  have nz (i) (hi : i < K-1) := (path.2.2.2 i hi).1

  intro sq tiny
  let Y := lg K
  let X := 2*(C+1)*(M:ℝ)^q
  have h : log M = N*log 2 := (div_mul_cancel₀ _ ShellBudget.log2.ne').symm
  have g : log K = Y*log 2 := (div_mul_cancel₀ _ ShellBudget.log2.ne').symm
  have pk : 0 < (K:ℝ) := by positivity
  have n : N ≤ 2*Y := ShellBudget.units mp (by exact_mod_cast sq) h g
  have yp : 0 ≤ Y := by linarith
  have cutoff (t : ℝ) (ht : t ≤ 14307/1000000*Y) : X*(2:ℝ)^t < K/1024 :=
    ShellBudget.exclude pk mp cp h g rfl big n tiny ht
  have long : 100000*N < K := by
    have lt := cutoff 0 (by positivity)
    rw [Real.rpow_zero,mul_one] at lt
    have n2 : N^2 ≤ X := (ShellBudget.slack mp rfl big).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
    nlinarith only [n2,lt,mul_le_mul_of_nonneg_left big np.le,np]
  have drift := avg (by linarith)
  let Z := C*(M:ℝ)^q
  have z : 0 < Z := by unfold Z;positivity
  have slack (d : 1 ≤ D) : 6/(5*D)*(Z+L*(1+c*N)) ≤ X := by
    have pd : 0 < D := by linarith
    have cl : c ≤ 1 := by have t : c ≤ 401/1000 := ShellBudget.exponent; linarith
    have extra : (L:ℝ)*(1+c*N) ≤ (M:ℝ)^q := by
      apply le_trans _ (ShellBudget.slack mp rfl big)
      nlinarith only [np,big,mul_le_mul_of_nonneg_right Lmax (by positivity : 0 ≤ 1+N),
        mul_le_mul_of_nonneg_right cl (show 0 ≤ (L:ℝ)*N by positivity),mul_le_mul_of_nonneg_left big np.le]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl extra) (by positivity))
    unfold X Z
    rw [mul_assoc 2 (C+1),add_mul C,one_mul]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)
  constructor
  · by_contra! few
    have fe : 1000*E ≤ K := by omega
    have budget : 1+6/10000000 ≤ (887:ℝ)/1000*D := by
      have a1 := ShellBudget.reserve K l a α kp lp ShellBudget.alpha.1 ShellBudget.alpha.2
        nz drift (by change 100*E ≤ K; omega)
      change 1+6/10000000 ≤ (if 1000*E ≤ K then (887:ℝ)/1000 else 888/1000)*D at a1
      simpa only [fe, ↓reduceIte] using a1
    have pd : 0 < D := by linarith
    let t := (16:ℝ)*(N+6*l)*E/(D*K)
    have ht : t ≤ 14307/1000000*Y :=
      ShellBudget.penalty pd pk (by positivity) np size n (by exact_mod_cast few) budget
    have j := (shiftBound K x a path lp 1 Z D one_pos
      xp z.le bound pd pay).1
    have less : (K:ℝ) ≤ X*(2:ℝ)^t := by
      apply ShellBudget.absorb (slack (by linarith))
      unfold t
      rw [← neg_div,← neg_mul,← neg_mul]
      exact j
    linarith only [less,cutoff t ht,pk]
  by_cases abundant : 563/1000*(K:ℝ) < b*Y
  · exact ⟨by change 9/1000*(K:ℝ) < b*Y;linarith,fun _ _ _ _ => abundant⟩
  have rare : 1000000*l*b ≤ K := by
    have u := mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) b)
    have v := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) b)
    exact_mod_cast (show (1000000:ℝ)*l*b ≤ K by linarith only [u,v,abundant,pk])
  have weight : 1+6/10000000 < (887:ℝ)/1000*D :=
    (Conjectures.Collatz.ShellWeightReserve K l a α kp lp ShellBudget.alpha.1
      ShellBudget.alpha.2 nz drift).2 rare
  have pd : 0 < D := by linarith
  have cpos : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) ShellBudget.log2.le
  have cc : c ≤ 401/1000 := ShellBudget.exponent
  have less : 6/(5*D)*Z ≤ X := by
    apply le_trans _ (slack (by linarith))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  let Q := (K:ℝ)-(6/5*L+(N+6*l)*b)/D
  have aL : (K:ℝ) - Q ≤ K/50000+1774/1000*(b*Y) := by
    unfold Q
    rw [sub_sub_cancel]
    exact ShellBudget.tail pk np (Nat.cast_nonneg b) n size Lmax long weight
  have part : (K:ℝ)/1024 ≤ Q := by linarith only [pk,aL,abundant]
  constructor
  · change 9/1000*(K:ℝ) < b*Y
    by_contra! few
    have good : 983/1000*(K:ℝ) ≤ Q := by linarith only [pk,aL,few]
    have qp : 0 < Q := by linarith
    let t := c*N*(K-Q)/Q
    have ht : t ≤ 14307/1000000*Y := ShellBudget.charged pk np n cpos cc good
    have j := (shiftBound K x a path lp 1 Z D one_pos
      xp z.le bound pd pay).2.2 qp
    have cmp : Q ≤ X*(2:ℝ)^t := by
      apply ShellBudget.absorb less
      unfold t
      rw [←neg_div,←neg_mul,←neg_mul]
      exact j
    exact (not_lt.mpr (part.trans cmp)) (cutoff t ht)
  intro m pm low rule
  have lower : (m:ℝ) ≤ M := by exact_mod_cast (low 0 kp).trans (mx 0 kp)
  have collar : ((M:ℝ)/m)^c ≤ (2:ℝ)^(14307/1000000*Y) :=
    ShellBudget.collar mp (by positivity) pk lower g yp cc (by exact_mod_cast rule)
  have j : Q ≤ 6/(5*D)*Z*((M:ℝ)/m)^c :=
    (shiftBound K x a path lp m Z D pm low (by positivity) bound pd pay).2.1
  have xp' : 0 < X := by unfold X;positivity
  exact False.elim ((not_lt.mpr (part.trans (j.trans
    (mul_le_mul less collar (by positivity) xp'.le)))) (cutoff _ le_rfl))

import Mathlib
import Conjectures.Collatz.ShellCensoredJensen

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


private lemma shrink {X Y A B x y : ℝ} (xp : 0 < X) (le : X ≤ Y)
    (b : 0 ≤ B) (ab : A ≤ B) (cost : Y*(2:ℝ)^(-A/Y) ≤ x) (cap : x ≤ y) :
    X*(2:ℝ)^(-B/X) ≤ y := by
  have yp := xp.trans_le le
  have m : A/Y ≤ B/X := (div_le_div_of_nonneg_right ab yp.le).trans
    (div_le_div_of_nonneg_left b xp le)
  rw [neg_div] at cost ⊢
  exact (mul_le_mul le (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg m)) (by positivity) yp.le).trans (cost.trans cap)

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


/-- Add the separate estimates by a common supporting line for the
perspective of the exponential. Empty parts need no special convention. -/
private lemma pool {s : ℕ} (V E : Fin s → ℝ) {b : ℝ} (pb : 0 ≤ b)
    (pv : ∀ r, 0 ≤ V r) (pe : ∀ r, 0 ≤ E r) :
    (∑ r, V r)*(2:ℝ)^(-b*(∑ r, E r)/(∑ r, V r)) ≤
      ∑ r, V r*(2:ℝ)^(-b*E r/V r) := by
  let v := ∑ r, V r
  let e := ∑ r, E r
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have nn : 0 ≤ v := sum_nonneg fun i _ => pv i
  rcases nn.eq_or_lt with z|pos
  · change v*_ ≤ _
    rw [← z,zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (pv _) (by positivity)
  let x := -b*e/v
  have line (r) : (V r + log 2*(-b*E r-x*V r))*(2:ℝ)^x ≤ V r*(2:ℝ)^(-b*E r/V r) := by
    rcases (pv r).eq_or_lt with z|g
    · rw [← z,zero_mul,mul_zero,sub_zero,zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos p.le (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pe r)))
        (by positivity)
    let y := -b*E r/V r
    have t := Real.add_one_le_exp (log 2*(y-x))
    have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (exp_pos (log 2*x)).le) g.le
    rw [← Real.exp_add,show log 2*(y-x)+log 2*x = log 2*y by ring] at m
    have u : (log 2*(y-x)+1)*V r = V r+log 2*(-b*E r-x*V r) := by unfold y;field_simp;ring
    rw [← u,Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num)]
    exact le_trans (le_of_eq (by ring)) m
  apply le_trans _ (sum_le_sum (s:=univ) (fun r _ => line r))
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum]
  change v*(2:ℝ)^x ≤ (v + log 2*(-b*e-x*v))*2^x
  rw [show x*v = -b*e from div_mul_cancel₀ _ pos.ne',sub_self,mul_zero,add_zero]

private lemma scale {N l V E c Z L U W P : ℝ}
    (lp : 0 < l) (nl : 10000000*l ≤ N)
    (vp : 0 ≤ V) (ep : 0 ≤ E) (cp : 0 ≤ c) (zp : 0 ≤ Z) (hp : 0 ≤ L)
    (mass : 10849/10000*l*V ≤ W)
    (miss : W-P ≤ 6/5*l*L) (cap : U ≤ 6/5*l*Z)
    (jensen : W*(2:ℝ)^(-((N+6*l)*l*(16*E))/W) ≤ U+(1+c*N)*(W-P)) :
    V*(2:ℝ)^(-(16*(922/1000)*N)*E/V) ≤ 6/5*(Z+L*(1+c*N)) := by
  have np : 0 ≤ N := by linarith
  rcases vp.eq_or_lt with z|pos
  · rw [← z,zero_mul];positivity
  let a : ℝ := 10849/10000
  have pa : 1 ≤ a := by unfold a;norm_num
  have ap : 0 < a := by linarith
  have b : N+6*l ≤ a*(922/1000*N) := by unfold a;linarith
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b lp.le)
    (show 0 ≤ 16*E by positivity)
  have good := shrink (by positivity : 0 < a*l*V) mass (by positivity) e jensen
    (add_le_add cap (mul_le_mul_of_nonneg_left miss (by positivity : 0 ≤ 1+c*N)))
  rw [show -(a*(922/1000*N)*l*(16*E))/(a*l*V) = -(16*(922/1000)*N)*E/V by
    field_simp] at good
  apply le_of_mul_le_mul_left _ lp
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left lp.le pa) vp) (by positivity)).trans ?_
  exact good.trans (le_of_eq (by ring))


/-- Restrict the source rows to points below Y. Targets above Y still
have the clipped height N, so that the omitted rows meet Jensen's hypothesis. -/
private lemma slice (js : Jensen) {K l L Y : ℕ} {x a : ℕ → ℕ}
    {v : ℕ → ℝ} {p : ℕ → ℕ → ℝ} {c N : ℝ}
    (pl : 0 < l) (nl : 10000000*(l:ℝ) ≤ N)
    (pY : 0 < Y) (nY : N = log Y/log 2) (pc : 0 ≤ c)
    (xp : ∀ i < K, 0 < x i)
    (recurrence : ∀ i < K-1, 0 < a i ∧ 2^a i * x (i+1) = 3*x i+1)
    (band : ∀ i : ℕ, 10849/10000*(l:ℝ) ≤ v i ∧ v i ≤ 6/5*l)
    (nn : ∀ i ∈ range K, ∀ j ∈ range K, 0 ≤ p i j)
    (row : ∀ i ∈ range K, (∑ j ∈ range K, p i j) = if L ≤ i then v i else 0)
    (col : ∀ j ∈ range K, (∑ i ∈ range K, p i j) ≤ v j)
    (cut : ∀ z < K-1, (∑ i ∈ range K, ∑ j ∈ range K,
      if j ≤ z ∧ z < i then p i j else 0) ≤ (N+6*l)*l)
    (ok : ℕ → ℕ → Prop)
    (supp : ∀ i ∈ range K, ∀ j ∈ range K, 0 < p i j →
      ∃ k : ℕ, j+k*l = i ∧ k*l ≤ L ∧ ok i k) :
    let A := (range K).filter fun i => x i ≤ Y
    let S := A.filter fun i => L ≤ i
    let J := (range (K-1)).filter fun j => ∃ i ∈ A, j < i ∧ i ≤ j+L
    let E := ∑ i ∈ J, (a i - 2)
    let score := fun i k => (2:ℝ)^(c*(∑ r ∈ range (k*l), ((a (i-1-r):ℝ)-log 3/log 2))
      - 16*((∑ r ∈ range (k*l), (a (i-1-r)-2) : ℕ):ℝ))
    ∃ k : ℕ → ℕ, (∀ i ∈ S, ok i (k i)) ∧
      (A.card:ℝ)*(2:ℝ)^(-(16*(922/1000)*N)*E/A.card) ≤
        6/5*((∑ i ∈ S, score i (k i)) + L*(1+c*N)) := by
  classical
  intro A S J E score
  let I := range K
  let p' := fun i j => if i ∈ A then p i j else 0
  let h := fun i => min (log (x i)/log 2) N
  let e := fun z => if z ∈ J then ((a z - 2:ℕ):ℝ) else 0
  let g := fun i j => (2:ℝ)^(c*(h j-h i)-16*load e i j)
  have pn : 0 ≤ N := by exact le_trans (by positivity) nl
  have sub : A ⊆ I := filter_subset _ _
  have size (i) (_hi : i ∈ I) : 0 < v i ∧ v i ≤ 6/5*l :=
    ⟨lt_of_lt_of_le (by positivity) (band i).1,(band i).2⟩
  have dom (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 0 ≤ p' i j ∧ p' i j ≤ p i j := by
    have := nn i hi j hj
    unfold p'
    split <;> simp [this]
  have np (i) (hi : i ∈ I) (j) (hj : j ∈ I) := (dom i hi j hj).1
  have rows (i) (hi : i ∈ I) : (∑ j ∈ I, p' i j) = if i ∈ S then v i else 0 := by
    by_cases m : i ∈ A
    · simp only [p',m,ite_true,S,mem_filter,true_and]
      exact row i hi
    · simp [p',S,m]
  have good (i) (hi : i ∈ I) : 0 ≤ v i ∧ 0 ≤ h i ∧ h i ≤ N ∧ (i ∉ A → h i = N) := by
    refine ⟨(size i hi).1.le,le_min (div_nonneg (Real.log_natCast_nonneg _) logtwo.le) pn,
      min_le_right _ _,?_⟩
    intro bad
    have lt : Y < x i := lt_of_not_ge fun w => bad (mem_filter.mpr ⟨hi,w⟩)
    apply min_eq_right
    rw [nY]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast lt.le)) logtwo.le
  have witness (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hp : 0 < p' i j) :
      ∃ k, ok i k ∧ g i j ≤ score i k := by
    have m : i ∈ A := by by_contra ht; simp [p',ht] at hp
    obtain ⟨k,eq,len,w⟩ := supp i hi j hj (hp.trans_le (dom i hi j hj).2)
    have low : h i = log (x i)/log 2 := by
      unfold h
      rw [nY,min_eq_left]
      exact div_le_div_of_nonneg_right (Real.log_le_log
        (by exact_mod_cast xp i (mem_range.mp hi)) (by exact_mod_cast (mem_filter.mp m).2)) logtwo.le
    have high : h j-h i ≤ log (x j)/log 2 - log (x i)/log 2 := by
      rw [low];exact sub_le_sub (min_le_left _ _) le_rfl
    have price : ((∑ r ∈ range (k*l), (a (i-1-r)-2) : ℕ):ℝ) = load e i j := by
      rw [Nat.cast_sum,reverse (fun z => ((a z-2:ℕ):ℝ)) eq]
      unfold load
      refine sum_congr rfl fun z hz => Eq.symm (ite_eq_left ?_)
      obtain ⟨jz,zi⟩ := mem_Ico.mp hz
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi;omega),i,m,zi,by omega⟩
    refine ⟨k,w,Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_⟩
    rw [price]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (high.trans (drift xp recurrence (mem_range.mp hi) eq)) pc) le_rfl
  obtain ⟨k,valid,cap⟩ := select ((filter_subset _ A).trans sub) size np rows
    (fun i _ j _ => by unfold g;positivity : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ g i j) witness
  have cost := charge p' e ((N+6*l)*l) (by intro z _; unfold e;split <;> positivity)
    (K:=K) (fun z hz => le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => by
       split
       · exact (dom i hi j hj).2
       · exact le_rfl) (cut z hz))
  have total : ∑ z ∈ range (K-1), e z = (E:ℝ) := by
    unfold e E
    rw [← sum_filter,Nat.cast_sum]
    congr 1
    exact Finset.ext fun z => mem_filter.trans (and_iff_right_of_imp fun hz => (mem_filter.mp hz).1)
  rw [total] at cost
  have paid : ∑ i ∈ I, ∑ j ∈ I, p' i j*(16*load e i j) ≤ (N+6*l)*l*(16*E) := by
    rw [mul_left_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤16))
    simp only [I,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => le_of_eq (mul_left_comm _ _ _)
  have jensen := (js I A v h p' (fun i j => 16*load e i j) N c _ sub pn pc
    (by positivity) good np (fun i hi => by
      rw [rows i hi]
      by_cases a : i ∈ A
      · rw [ite_eq_left a]
        split
        · exact le_rfl
        · exact (size i hi).1.le
      · simp [S,a]) (fun j hj => (sum_le_sum fun i hi => (dom i hi j hj).2).trans
        (col j hj)) paid).2
  have mass : 10849/10000*(l:ℝ)*A.card ≤ ∑ i ∈ A, v i := by
    rw [mul_comm _ (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => (band i).1
  have miss : (∑ i ∈ A, v i) - (∑ i ∈ I, ∑ j ∈ I, p' i j) ≤ 6/5*(l:ℝ)*L := by
    rw [sum_congr rfl rows,← sum_filter]
    have eq : I.filter (· ∈ S) = S := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hx => sub (mem_filter.mp hx).1)
    rw [eq]
    unfold S
    rw [sum_filter (fun i => L ≤ i),← sum_sub_distrib]
    have less : A.filter (fun i => i < L) ⊆ range L :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    calc
      _ ≤ ∑ i ∈ A, if i < L then (6:ℝ)/5*l else 0 := by
        refine sum_le_sum fun i _ => ?_
        by_cases u : L ≤ i
        · simp [u,not_lt.mpr u]
        · simpa [u,not_le.mp u] using (band i).2
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        have c := card_le_card less
        rw [card_range] at c
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast c) (by positivity)
  exact ⟨k,valid,scale (by positivity) nl (by positivity) (by positivity) pc
    (sum_nonneg fun i _ => by unfold score;positivity) (by positivity) mass miss cap jensen⟩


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

theorem Conjectures.Collatz.ShellFamily : (by
  classical
  exact (let arc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      0 < K ∧ Set.InjOn x (Set.Iio K) ∧ (∀ i < K, x i % 2 = 1) ∧
      (∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i+1) = 3 * x i + 1);
    let lg := fun z : ℝ => Real.log z / Real.log 2;
    let α := lg 3;
    let c := lg (33 / 25);
    ∀ (s Y : ℕ) (K : Fin s → ℕ) (x a : Fin s → ℕ → ℕ),
    (∀ r, arc (K r) (x r) (a r)) →
    (∀ r t, ∀ i < K r, ∀ j < K t, x r i = x t j → r = t) →
    let N := lg Y;
    10000000 ≤ N →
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
    let A := fun r => (Finset.range (K r)).filter fun i => x r i ≤ Y;
    let S := fun r => (A r).filter fun i => L ≤ i;
    let J := fun r => (Finset.range (K r - 1)).filter fun j =>
      ∃ i ∈ A r, j < i ∧ i ≤ j + L;
    let V := ∑ r, (A r).card;
    let E := ∑ r, ∑ j ∈ J r, (a r j - 2);
    ∀ Z : ℝ, 0 ≤ Z →
    (∀ k : Fin s → ℕ → ℕ, (∀ r, ∀ i ∈ S r, ok (a r) i (k r i)) →
      (∑ r, ∑ i ∈ S r, score (a r) i (k r i)) ≤ Z) →
    (V : ℝ) * (2 : ℝ) ^ ((-16 : ℝ) * (922 / 1000) * N * E / V) ≤
      (6 : ℝ) / 5 * (Z + s * (L : ℝ) * (1 + c * N)))) := by
  classical
  intro arc lg α c s Y K x a paths _ N big l L R w ok cost score A S J V E Z _ cap
  have pc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) ArcTransfer.logtwo.le
  have pY : 0 < Y := by
    by_contra! no
    have t : N = 0 := by simp [N,lg,Nat.eq_zero_of_le_zero no]
    linarith
  have pl : 0 < l := Nat.floor_pos.mpr ((one_le_div (by norm_num)).mpr big)
  have nl : 10000000*(l:ℝ) ≤ N := by
    have h := Nat.floor_le (show 0 ≤ N/10000000 by linarith)
    change (l:ℝ) ≤ N/10000000 at h
    linarith
  let u := fun r => (A r).card
  let e := fun r => ∑ i ∈ J r, (a r i-2)
  let b := 16*(922/1000)*N
  have one (r : Fin s) : ∃ k : ℕ → ℕ, (∀ i ∈ S r, ok (a r) i (k i)) ∧
      (u r:ℝ)*(2:ℝ)^(-b*(e r:ℝ)/u r) ≤
        6/5*((∑ i ∈ S r, score (a r) i (k i)) + L*(1+c*N)) := by
    have band (i) : 10849/10000*(l:ℝ) ≤ w (a r) i ∧ w (a r) i ≤ 6/5*l :=
      ArcTransfer.bands (a r) l α ArcTransfer.alpha.1 ArcTransfer.alpha.2 i
    obtain ⟨p,nn,row,col,supp,cut⟩ := stripPlan (K r) l N (w (a r)) pl nl (fun i _ => band i)
    have pos (i) (hi : i < K r) : 0 < x r i := by have := (paths r).2.2.1 i hi;omega
    have support (i) (hi : i ∈ range (K r)) (j) (hj : j ∈ range (K r)) (hp : 0 < p i j) :
        ∃ k, j+k*l = i ∧ k*l ≤ L ∧ ok (a r) i k := by
      obtain ⟨k,eq,bnd,win⟩ := supp i hi j hj hp
      exact ⟨k,eq,bnd,by omega,win⟩
    exact ArcTransfer.slice Conjectures.Collatz.ShellCensoredJensen pl nl pY rfl pc
      pos (paths r).2.2.2 band nn row col cut (ok (a r)) support
  choose k hk using one
  have valid := cap k (fun r => (hk r).1)
  have total := sum_le_sum (s:=univ) (fun r _ => (hk r).2)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have pn : 0 ≤ N := by linarith
  have pooled := ArcTransfer.pool (fun r => (u r:ℝ)) (fun r => (e r:ℝ))
    (show 0 ≤ b by unfold b;positivity) (fun _ => by positivity) (fun _ => by positivity)
  change ((∑ r, u r : ℕ):ℝ)*(2:ℝ)^((-16)*(922/1000)*N*((∑ r, e r:ℕ):ℝ)/
    ((∑ r, u r:ℕ):ℝ)) ≤ _
  rw [Nat.cast_sum,Nat.cast_sum,show (-16:ℝ)*(922/1000)*N = -b by unfold b;ring]
  refine (pooled.trans total).trans ?_
  rw [mul_assoc (s:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add valid le_rfl) (by norm_num)

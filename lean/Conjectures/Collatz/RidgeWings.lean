import Mathlib
import Conjectures.Collatz.RidgeMass
import Conjectures.Collatz.PeakHarmonic

open Finset Real

namespace ComplementaryArc

variable {A : ℕ} {Y : ℕ → ℕ}

private def J (Y : ℕ → ℕ) (u v : ℕ) := (Ico u v).filter (fun i => Y i % 2 = 1)

private lemma join {u v w : ℕ} (a : u ≤ v) (b : v ≤ w) :
    (J Y u v).card + (J Y v w).card = (J Y u w).card := by
  unfold J
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ← filter_union,Ico_union_Ico_eq_Ico a b]

private lemma split {u v : ℕ} (a : u ≤ v) (b : v ≤ A+u)
    (per : ∀ i, Y (A+i) = Y i) (g : ℕ → ℝ) :
    (∑ i ∈ J Y u v, g (Y i)) + (∑ i ∈ J Y v (A+u), g (Y i)) =
      ∑ i ∈ J Y 0 A, g (Y i) := by
  let f := fun i => if Y i % 2 = 1 then g (Y i) else (0:ℝ)
  have e (s t : ℕ) : (∑ i ∈ J Y s t, g (Y i)) = ∑ i ∈ Ico s t, f i := sum_filter _ _
  rw [e,e,e,sum_Ico_consecutive f a b,sum_Ico_eq_sub f (by omega),Nat.Ico_zero_eq_range,
    sum_range_add]
  simp [f,per]

private lemma count {u v : ℕ} (a : u ≤ v) (b : v ≤ A+u)
    (per : ∀ i, Y (A+i) = Y i) :
    (J Y u v).card + (J Y v (A+u)).card = (J Y 0 A).card := by
  have h := split a b per (fun _ => 1)
  simp at h
  exact_mod_cast h

/-- Use lower bounds for the height increments on the complementary arc.
This gives a one-sided estimate on any arc with just one full-cycle defect. -/
private lemma rise {h : ℕ → ℝ} {a : ℝ} (per : ∀ i, Y (A+i) = Y i)
    (perh : ∀ i, h (A+i) = h i)
    (step : ∀ i, (if Y i % 2 = 1 then a else 0) - 1 ≤ h (i+1) - h i)
    {s n : ℕ} (sn : s ≤ n) (na : n ≤ A) :
    h n - h s ≤ a*(J Y s n).card - ((n:ℝ)-s) +
      ((A:ℝ)-a*(J Y 0 A).card) := by
  have low := sum_le_sum (s:=Ico n (A+s)) (fun i _ => step i)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_add,sum_Ico_sub h (by omega),perh] at low
  have eq : ((J Y s n).card:ℝ)+(J Y n (A+s)).card = (J Y 0 A).card :=
    by exact_mod_cast count sn (by omega) per
  unfold J at *
  rw [← eq]
  linarith only [low]

private lemma height_step (y z : ℕ) (py : 0 < y) (pz : 0 < z)
    (odd : y % 2 = 1 → 2*z = 3*y+1) (even : y % 2 ≠ 1 → 2*z = y) :
    (if y % 2 = 1 then log 3/log 2 else 0) - 1 ≤ log z/log 2 - log y/log 2 := by
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← sub_div,le_div_iff₀ l,sub_mul,one_mul]
  have e := Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (show (z:ℝ) ≠ 0 by positivity)
  split
  next h =>
    rw [div_mul_cancel₀ _ l.ne']
    have a := Real.log_le_log (by positivity : (0:ℝ) < 3*y)
      (by exact_mod_cast (show 3*y ≤ 2*z by rw [odd h];omega) : (3:ℝ)*y ≤ 2*z)
    rw [Real.log_mul (by norm_num) (by positivity)] at a
    linarith only [e,a]
  next h =>
    rw [show (2:ℝ)*z = y by exact_mod_cast even h] at e
    linarith only [e]

end ComplementaryArc

theorem Conjectures.Collatz.RidgeWings : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => X i x); let Wing : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x A R s n e => s < n ∧ n < e ∧ e ≤ A ∧ X n x = M A x ∧ X s x ≤ R * x ∧ X e x ≤ R * x ∧ (∀ i ∈ Finset.Ioo s e, R * x < X i x); let U : ℕ → ℕ → ℕ → ℕ := fun x s n => ((Finset.Ico s n).filter (fun i => X i x % 2 = 0)).card; ∀ x A R s n e : ℕ, Btm x A → 0 < R → Wing x A R s n e → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → let b : ℝ := 1 / (2 * Real.log 2) + (1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) / 2; let k : ℝ := (W A x : ℝ); let l : ℝ := (((J x (s + 1) e).card) : ℝ); 3 * (x : ℝ) * Real.log 2 * D A x ≤ b * (k - l) + (q : ℝ) * (1 + D A x) / 2 + l / (R : ℝ) ∧ Real.log ((M A x : ℝ) / ((R : ℝ) * (x : ℝ))) / Real.log 2 + (U x s n : ℝ) + (a - 1) * ((J x n e).card : ℝ) ≤ (a - 1) * (l + 1) + D A x)) := by
  classical
  intro T X O W C a D Btm J M Wing U x A R s n e BT rp wing p q qp cop b k l
  obtain ⟨sn,ne,ea,mx,low,_,above⟩ := wing
  obtain ⟨cyc,bt⟩ := BT
  obtain ⟨xp,ap,ret,_⟩ := id cyc
  let Y := fun i => X i x
  have start : Y 0 = x := rfl
  have nextY (i) : Y (i+1) = T (Y i) := rfl
  have per (i) : Y (A+i) = Y i := by
    induction i with
    | zero => exact ret
    | succ i ih => rw [← Nat.add_assoc,nextY,nextY i,ih]
  have floorY (i) (hi : i < A + (s+1)) : x ≤ Y i := by
    by_cases h : i < A
    · exact bt i h
    rw [show i = A+(i-A) by omega,per]
    exact bt _ (by omega)
  have py (i) : 0 < Y i := by
    induction i with
    | zero => exact xp
    | succ i ih =>
      rw [nextY]
      unfold T
      split <;> omega
  have zero : J x 0 A = O A x := by simp [J,O]
  have total (u v) (uv : u ≤ v) (va : v ≤ A+u) :
      (J x u v).card + (J x v (A+u)).card = W A x := by
    change _ = (O A x).card
    rw [← zero]
    exact ComplementaryArc.count uv va per
  have log2 : 0 < log 2 := Real.log_pos (by norm_num)
  constructor
  · obtain ⟨_,_,harm⟩ := Conjectures.Collatz.PeakHarmonic x A xp ap ret
    have split := ComplementaryArc.split (u:=s+1) (v:=e) (by omega) (by omega)
      per (fun y => (x:ℝ)/y)
    change (∑ i ∈ J x (s+1) e, (x:ℝ)/Y i) +
      (∑ i ∈ J x e (A+(s+1)), (x:ℝ)/Y i) = ∑ i ∈ J x 0 A, (x:ℝ)/Y i at split
    have cap := Conjectures.Collatz.RidgeMass x A cyc e (A+(s+1)) (by omega)
      (by omega) p q qp cop x xp (fun i hi => floorY i (mem_Ico.mp (mem_filter.mp hi).1).2)
    have number : ((J x e (A+(s+1))).card:ℝ) = k-l := by
      rw [eq_sub_iff_add_eq,add_comm]
      unfold k l
      exact_mod_cast total (s+1) e (by omega) (by omega)
    change (∑ i ∈ J x e (A+(s+1)), (x:ℝ)/Y i) ≤
      b*((J x e (A+(s+1))).card:ℝ) + q*(1+D A x)/2 at cap
    rw [number] at cap
    have short : (∑ i ∈ J x (s+1) e, (x:ℝ)/Y i) ≤ l/R := by
      calc
        _ ≤ ∑ _i ∈ J x (s+1) e, (1:ℝ)/R := by
          apply sum_le_sum
          intro i hi
          obtain ⟨a1,a2⟩ := mem_Ico.mp (mem_filter.mp hi).1
          have h := above i (mem_Ioo.mpr ⟨by omega,a2⟩)
          rw [div_le_div_iff₀ (by exact_mod_cast py i) (by positivity),one_mul,mul_comm]
          exact_mod_cast h.le
        _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold l; ring
    have harm' := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) x)
    change (x:ℝ)*(D A x * log 2) ≤ (x:ℝ)*((∑ i ∈ O A x, 1/(Y i:ℝ))/3) at harm'
    rw [← zero,← mul_div_assoc,Finset.mul_sum] at harm'
    simp only [← mul_div_assoc,mul_one] at harm'
    linarith only [harm',short,cap,split]
  · let h := fun i => log (Y i)/log 2
    have step (i) : (if Y i % 2 = 1 then a else 0) - 1 ≤ h (i+1) - h i := by
      refine ComplementaryArc.height_step (Y i) (Y (i+1)) (py i) (py (i+1)) ?_ ?_
      · intro o
        rw [nextY]
        unfold T
        split <;> omega
      · intro v
        rw [nextY]
        unfold T
        split <;> omega
    have rise := ComplementaryArc.rise per (h:=h) (by intro i; simp [h,per]) step sn.le
      (by omega)
    change h n - h s ≤ a*((J x s n).card:ℝ) - ((n:ℝ)-s) +
      ((A:ℝ)-a*(J x 0 A).card) at rise
    rw [zero] at rise
    have rel : (U x s n:ℝ) + (J x s n).card = (n:ℝ)-s := by
      have q1 := card_filter_add_card_filter_not (s:=Ico s n) (fun i => X i x % 2 = 1)
      have f : ((Ico s n).filter fun i => ¬ X i x % 2 = 1) =
          ((Ico s n).filter fun i => X i x % 2 = 0) := by
        apply filter_congr
        intro i _
        omega
      rw [f,Nat.card_Ico] at q1
      rw [add_comm,← Nat.cast_sub sn.le]
      exact_mod_cast q1
    have link : ((J x s n).card:ℝ)+(J x n e).card ≤ l+1 := by
      have c1 : (J x s n).card + (J x n e).card = (J x s e).card :=
        ComplementaryArc.join (Y:=Y) sn.le ne.le
      have c2 : (J x s (s+1)).card + (J x (s+1) e).card = (J x s e).card :=
        ComplementaryArc.join (Y:=Y) (u:=s) (v:=s+1) (w:=e) (by omega) (by omega)
      have c3 : (J x s (s+1)).card ≤ 1 := by
        exact (card_filter_le _ _).trans (by simp)
      unfold l
      exact_mod_cast (show (J x s n).card+(J x n e).card ≤ (J x (s+1) e).card+1 by omega)
    have larg : 0 ≤ a-1 := sub_nonneg.mpr ((one_le_div log2).mpr
      (Real.log_le_log (by norm_num) (by norm_num)))
    have cut : log ((M A x:ℝ)/((R:ℝ)*x)) / log 2 ≤ h n - h s := by
      change Y n = M A x at mx
      have compare := Real.log_le_log (by exact_mod_cast py s : 0 < (Y s:ℝ))
        (show (Y s:ℝ) ≤ (R:ℝ)*x by exact_mod_cast low)
      unfold h
      rw [← mx,Real.log_div (by exact_mod_cast (py n).ne') (by positivity),← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_sub_left compare _) log2.le
    change _ ≤ _ + ((A:ℝ)-a*(O A x).card)
    linarith only [cut,rel,rise,mul_le_mul_of_nonneg_left link larg]

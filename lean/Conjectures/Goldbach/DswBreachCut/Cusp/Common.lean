import Conjectures.Goldbach.DswBreachCut.Reflection.Final03
import Conjectures.Goldbach.DswBreachCut.Cusp.Selberg
import Conjectures.Goldbach.DswBreachCut.Cusp.Boxes
import Conjectures.Goldbach.DswBreachCut.Cusp.Dispersion
import Conjectures.Goldbach.DswBreachCut.Cusp.Gram

-- Adapted from the verified proof by xiao-qiu-qiu, 4f319140d5.
-- Namespace and module paths changed for the progression bound.
-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.CommonEnergy
namespace BreachPort
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open FruitG1.Selberg FruitG1.Dispersion FruitG1.Collapse

noncomputable section
namespace FruitG1.CommonEnergy

variable {F : Type} [Field F] [Fintype F]

def off (ψ : AddChar F ℂ) (z Y H b : ℕ) (W h : F[X]) {k : ℕ} (C : M F k) : ℂ :=
  ∑ p ∈ modPairs z h, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * ∑ ξ : V F b, ∑ U : M F Y,
      Selberg.determinant ψ (p.1.val*p.2.val*W*U.val) h
        (delta p.1.val p.2.val t.val t'.val) (C.val * ξ.val)

def solutions (N B h : F[X]) : Finset (V F N.natDegree) :=
  univ.filter fun A => N ∣ A.val*B-h

def kernel (ψ : AddChar F ℂ) (H : ℕ) (N A : F[X]) : ℂ :=
  ∑ t ∈ frequencies F H, ψ (-(t.val.coeff (H-1))) *
    residueChar F ψ N (t.val*A)

def entry (ψ : AddChar F ℂ) (H : ℕ) (P D B h a : F[X]) : ℂ :=
  ∑ A ∈ (solutions (P*D) B h).filter (fun A => D ∣ A.val-a),
    kernel ψ H (P*D) A.val

variable {P R D N B h A : F[X]} {H z L b : ℕ} {ψ : AddChar F ℂ}

omit [Fintype F] in
lemma coprime_of_solution (hc : IsCoprime P h) (hs : P ∣ A*B-h) :
    IsCoprime B P := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨x,y,he⟩ := hc
  exact ⟨y*A,x-y*k,by linear_combination he + y*hk⟩

/- A difference of solutions is a multiple of D. Cancel D first,
   so no condition on the common divisors of P and D enters. -/
omit [Fintype F] in
lemma unique_lift (hd : D.Monic) (hc : IsCoprime B P)
    {x y : F[X]} (hx : P*D ∣ x*B-h) (hy : P*D ∣ y*B-h)
    (he : D ∣ x-y) : P*D ∣ x-y := by
  obtain ⟨k,hk⟩ := he
  have ht := dvd_sub hx hy
  rw [sub_sub_sub_cancel_right, ← sub_mul, hk, mul_assoc, mul_comm P D,
    mul_dvd_mul_iff_left hd.ne_zero] at ht
  rw [hk,mul_comm P D,mul_dvd_mul_iff_left hd.ne_zero]
  exact hc.symm.dvd_of_dvd_mul_right ht

lemma entry_eq (hp : P.Monic) (hd : D.Monic) (hc : IsCoprime P h)
    (hs : P*D ∣ A*B-h) {a : F[X]} (he : D ∣ A-a)
    (ψ : AddChar F ℂ) (H : ℕ) :
    entry ψ H P D B h a = kernel ψ H (P*D) A := by
  have hm := hp.mul hd
  let x := rep hm A
  have hx : P*D ∣ x.val-A := rep_mod hm A
  have hx' : P*D ∣ x.val*B-h := by
    simpa only [sub_mul, sub_add_sub_cancel] using
      dvd_add (dvd_mul_of_dvd_left hx B) hs
  have hxa : D ∣ x.val-a := by
    simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_left D P).trans hx) he
  have hu := coprime_of_solution hc ((dvd_mul_right P D).trans hs)
  unfold entry
  have hxm : x ∈ (solutions (P*D) B h).filter (fun y => D ∣ y.val-a) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx'⟩,hxa⟩
  rw [sum_eq_single_of_mem x hxm]
  · unfold kernel
    refine sum_congr rfl fun t _ => congrArg (ψ (-(t.val.coeff (H-1))) * ·) ?_
    apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hx _
  · intro y hy hne
    obtain ⟨hy',hya⟩ := mem_filter.mp hy
    exact False.elim (hne (eq_of_mod hm (unique_lift hd hu (mem_filter.mp hy').2 hx'
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hya hxa))))

lemma entry_zero (hc : IsCoprime P h) (hu : ¬ IsCoprime B P)
    (ψ : AddChar F ℂ) (H : ℕ) (D a : F[X]) :
    entry ψ H P D B h a = 0 := by
  refine sum_eq_zero fun x hx => False.elim (hu (coprime_of_solution (A := x.val) hc ?_))
  exact (dvd_mul_right P D).trans (mem_filter.mp (mem_filter.mp hx).1).2

lemma lift_exists (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime B P)
    {a : F[X]} (ha : D ∣ a*B-h) :
    ∃ x ∈ solutions (P*D) B h, D ∣ x.val-a := by
  obtain ⟨s,hs⟩ := ha
  let k := -s*polyModInv P B
  have hk : P ∣ k*B-(-s) := (solve_linear hu k (-s)).mpr (by unfold k; rw [sub_self]; exact dvd_zero _)
  let r := a+D*k
  have hr : P*D ∣ r*B-h := by
    rw [show r*B-h = D*(k*B-(-s)) by unfold r; linear_combination hs,
      mul_comm P D]
    exact mul_dvd_mul_left D hk
  let x := rep (hp.mul hd) r
  have hx : P*D ∣ x.val-r := rep_mod _ _
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simpa only [sub_mul,sub_add_sub_cancel] using dvd_add (dvd_mul_of_dvd_left hx B) hr
  · have hr' : D ∣ r-a := by unfold r; rw [add_sub_cancel_left]; exact dvd_mul_right _ _
    simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_left D P).trans hx) hr'

lemma sum_change {E : Type} [AddCommMonoid E]
    (hp : P.Monic) (hd : D.Monic) (B : F[X]) (hc : IsCoprime P h ∨ IsCoprime B P)
    (f g : F[X] → E) (h0 : ¬ IsCoprime B P → ∀ a, f a = 0)
    (he : ∀ x a : F[X], P*D ∣ x*B-h → D ∣ x-a → f a = g x) :
    (∑ a ∈ solutions D B h, f a.val) = ∑ x ∈ solutions (P*D) B h, g x.val := by
  by_cases hu : IsCoprime B P
  · symm
    refine sum_bij (fun x _ => rep hd x.val) ?_ ?_ ?_ ?_
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have hs := (dvd_mul_left D P).trans (mem_filter.mp hx).2
      simpa only [sub_mul,sub_add_sub_cancel] using
        dvd_add (dvd_mul_of_dvd_left (rep_mod hd x.val) B) hs
    · intro x hx y hy heq
      have hdv : D ∣ x.val-y.val := by
        have ha := rep_mod hd x.val
        rw [heq] at ha
        simpa only [sub_sub_sub_cancel_left] using dvd_sub (rep_mod hd y.val) ha
      exact eq_of_mod (hp.mul hd)
        (unique_lift hd hu (mem_filter.mp hx).2 (mem_filter.mp hy).2 hdv)
    · intro a ha
      obtain ⟨x,hx,hxa⟩ := lift_exists hp hd hu (mem_filter.mp ha).2
      refine ⟨x,hx,eq_of_mod hd ?_⟩
      simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hd x.val) hxa
    · intro x hx
      exact (he _ _ (mem_filter.mp hx).2 (dvd_sub_comm.mp (rep_mod hd x.val))).symm
  · refine Eq.trans (b := (0:E)) (sum_eq_zero fun a _ => h0 hu a.val) ?_
    symm
    exact sum_eq_zero fun x hx => False.elim
      (hu (coprime_of_solution (hc.resolve_right hu) ((dvd_mul_right P D).trans (mem_filter.mp hx).2)))

lemma entry_column (hp : P.Monic) (hd : D.Monic) (hc : IsCoprime P h)
    (hu : IsCoprime B D) (ψ : AddChar F ℂ) (H : ℕ) :
    entry ψ H P D B h (rep hd (h*polyModInv D B)).val =
      column ψ H h (P*D) B := by
  by_cases hb : IsCoprime B P
  · have hboth := hb.mul_right hu
    have hs : P*D ∣ h*polyModInv (P*D) B*B-h :=
      (solve_linear hboth _ _).mpr (by rw [sub_self]; exact dvd_zero _)
    have hdv : D ∣ h*polyModInv (P*D) B-(rep hd (h*polyModInv D B)).val := by
      have h1 := dvd_mul_of_dvd_right (inv_descent (dvd_mul_left D P) hboth) h
      rw [mul_sub] at h1
      simpa only [sub_add_sub_cancel] using
        dvd_add h1 (dvd_sub_comm.mp (rep_mod hd (h*polyModInv D B)))
    rw [entry_eq hp hd hc hs hdv, column, ite_eq_left hboth,kernel]
    exact sum_congr rfl fun t _ => by rw [← mul_assoc,mul_comm t.val h]
  · rw [entry_zero hc hb,column,ite_eq_right (fun h' => hb (IsCoprime.mul_right_iff.mp h').1)]

def point (ψ : AddChar F ℂ) (z H : ℕ) (D B h : F[X]) : ℝ :=
  ∑ a ∈ solutions D B h, ‖∑ P ∈ primes z h, entry ψ H P.val D B h a.val‖^2

lemma point_le {D : F[X]} (hd : D.Monic) (ψ : AddChar F ℂ) (z H : ℕ) (B h : F[X]) :
    ‖∑ P ∈ primes z h, column ψ H h (P.val*D) B‖^2 ≤ point ψ z H D B h := by
  by_cases hu : IsCoprime B D
  · let a := rep hd (h*polyModInv D B)
    have ha : a ∈ solutions D B h :=
      mem_filter.mpr ⟨mem_univ _,(solve_linear hu _ _).mpr (rep_mod hd _)⟩
    have he (P : M F z) (hp : P ∈ primes z h) :=
      entry_column P.property.1 hd (mem_filter.mp hp).2.2 hu ψ H
    unfold point
    rw [← sum_congr rfl he]
    exact single_le_sum (f := fun x : V F D.natDegree =>
      ‖∑ P ∈ primes z h, entry ψ H P.val D B h x.val‖^2) (fun _ _ => sq_nonneg _) ha
  · have he (P : M F z) : ¬ IsCoprime B (P.val*D) :=
      fun hc => hu (IsCoprime.mul_right_iff.mp hc).2
    simp only [column,he,ite_false,sum_const_zero,norm_zero,show (0:ℝ)^2 = 0 by norm_num,point]
    exact sum_nonneg fun _ _ => sq_nonneg _

lemma pair_phase (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (ψ : AddChar F ℂ) (A t t' : F[X]) :
    residueChar F ψ (P*D) (t*A) * conj (residueChar F ψ (R*D) (t'*A)) =
      residueChar F ψ (P*R*D) (delta P R t t'*A) := by
  rw [← char_scale ψ hr (hp.mul hd),← char_scale ψ hp (hr.mul hd),
    show R*(P*D) = P*R*D by ring,← mul_assoc P R D,conj_residueChar,← residueChar_add]
  congr 1
  unfold delta
  ring

lemma kernel_pair (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (ψ : AddChar F ℂ) (H : ℕ) (A : F[X]) :
    kernel ψ H (P*D) A * conj (kernel ψ H (R*D) A) =
      ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
        residueChar F ψ (P*R*D) (delta P R t.val t'.val*A) := by
  simp only [kernel,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  rw [signs,← pair_phase hp hr hd]
  ring

lemma cross_lift (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (hph : IsCoprime P h) (hrh : IsCoprime R h)
    (ψ : AddChar F ℂ) (H : ℕ) (B : F[X]) :
    (∑ a ∈ solutions D B h, entry ψ H P D B h a.val * conj (entry ψ H R D B h a.val)) =
      ∑ A ∈ solutions (P*R*D) B h,
        kernel ψ H (P*D) A.val * conj (kernel ψ H (R*D) A.val) := by
  refine sum_change (hp.mul hr) hd B (Or.inl (hph.mul_left hrh))
    (fun a => entry ψ H P D B h a * conj (entry ψ H R D B h a))
    (fun x => kernel ψ H (P*D) x * conj (kernel ψ H (R*D) x)) ?_ ?_
  · intro hu a
    by_cases hc : IsCoprime B P
    · have hneg : ¬ IsCoprime B R := fun h' => hu (hc.mul_right h')
      rw [entry_zero hrh hneg,map_zero,mul_zero]
    · rw [entry_zero hph hc,zero_mul]
  · intro x a hx hxa
    have hxP := (mul_dvd_mul_right (dvd_mul_right P R) D).trans hx
    have hxR := (mul_dvd_mul_right (dvd_mul_left R P) D).trans hx
    rw [entry_eq hp hd hph hxP hxa,entry_eq hr hd hrh hxR hxa]

lemma diagonal_lift (hp : P.Monic) (hd : D.Monic) (hph : IsCoprime P h)
    (ψ : AddChar F ℂ) (H : ℕ) (B : F[X]) :
    (∑ a ∈ solutions D B h, ‖entry ψ H P D B h a.val‖^2) =
      ∑ A ∈ solutions (P*D) B h, ‖kernel ψ H (P*D) A.val‖^2 := by
  refine sum_change hp hd B (Or.inl hph) (fun a => ‖entry ψ H P D B h a‖^2)
    (fun x => ‖kernel ψ H (P*D) x‖^2) ?_ ?_
  · intro hu a
    simp [entry_zero hph hu]
  · intro x a hx hxa
    rw [entry_eq hp hd hph hx hxa]

variable {C X : F[X]} {k : ℕ}

lemma solutions_congr (hv : N ∣ X-B) (h : F[X]) :
    solutions N X h = solutions N B h := by
  ext a
  have he : N ∣ a.val*X-h-(a.val*B-h) := by
    rw [sub_sub_sub_cancel_right,← mul_sub]
    exact dvd_mul_of_dvd_right hv _
  simp only [solutions,mem_filter,mem_univ,true_and]
  exact ⟨fun ha => (dvd_sub_right ha).mp he,fun ha => (dvd_sub_left ha).mp he⟩

/- First lift the second coordinate. Its value is used only at a base solution. -/
def second (P D C X a : F[X]) : F[X] :=
  if hs : ∃ y ∈ solutions (P*D) C X, D ∣ y.val-a
  then (Classical.choose hs).val else 0

def weighted (ψ : AddChar F ℂ) (H : ℕ) (P D C X h a u : F[X]) : ℂ :=
  entry ψ H P D (second P D C X a) h u

lemma weighted_eq (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime C P)
    {a : F[X]} (hb : P*D ∣ B*C-X) (ha : D ∣ B-a)
    (ψ : AddChar F ℂ) (H : ℕ) (h u : F[X]) :
    weighted ψ H P D C X h a u = entry ψ H P D B h u := by
  have hbase : D ∣ a*C-X := by
    have ht := dvd_mul_of_dvd_left (dvd_sub_comm.mp ha) C
    simpa only [sub_mul,sub_add_sub_cancel] using dvd_add ht ((dvd_mul_left D P).trans hb)
  have ht := lift_exists hp hd hu hbase
  obtain ⟨hy,hya⟩ := Classical.choose_spec ht
  have hc : P*D ∣ (Classical.choose ht).val-B :=
    unique_lift hd hu (mem_filter.mp hy).2 hb
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hya ha)
  unfold weighted entry second
  rw [dite_eq_left ht,solutions_congr hc]

def enlarged (ψ : AddChar F ℂ) (z H : ℕ) (D C X h : F[X]) : ℝ :=
  ∑ a ∈ solutions D C X, ∑ u ∈ solutions D a.val h,
    ‖∑ P ∈ primes z h, weighted ψ H P.val D C X h a.val u.val‖^2

lemma short_unit {k : ℕ} (hkz : k < z) {P : M F z} (hp : P ∈ primes z h)
    (C : M F k) : IsCoprime C.val P.val := by
  apply IsCoprime.symm
  apply (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr
  intro hd
  have ht := natDegree_le_of_dvd hd C.property.1.ne_zero
  rw [P.property.2,C.property.2] at ht
  exact hkz.not_ge ht

lemma enlarge_point {k : ℕ} (hd : D.Monic) (hkz : k < z)
    (ψ : AddChar F ℂ) (H : ℕ) (B h : F[X]) (C : M F k) :
    point ψ z H D B h ≤ enlarged ψ z H D C.val (B*C.val) h := by
  let a := rep hd B
  have ha : D ∣ B-a.val := dvd_sub_comm.mp (rep_mod hd B)
  have hb : a ∈ solutions D C.val (B*C.val) :=
    mem_filter.mpr ⟨mem_univ _,by rw [← sub_mul]; exact dvd_mul_of_dvd_left (rep_mod hd B) _⟩
  unfold enlarged
  refine le_trans ?_ (single_le_sum (f := fun x : V F D.natDegree =>
    ∑ u ∈ solutions D x.val h, ‖∑ P ∈ primes z h,
      weighted ψ H P.val D C.val (B*C.val) h x.val u.val‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hb)
  rw [← solutions_congr ha]
  apply le_of_eq
  unfold point
  refine sum_congr rfl fun u _ => ?_
  have he (P : M F z) (hp : P ∈ primes z h) :=
    weighted_eq P.property.1 hd (short_unit hkz hp C)
      (show P.val*D ∣ B*C.val-B*C.val by rw [sub_self]; exact dvd_zero _) ha ψ H h u.val
  rw [sum_congr rfl he]

lemma expand_energy {W : F[X]} (hw : W.Monic) {v g k : ℕ} (hg : k < g)
    (hkz : k < z) (ψ : AddChar F ℂ) (Y H : ℕ) (h : F[X]) (C : M F k) :
    energy ψ z Y H v W h ≤
      ∑ U : M F Y, ∑ X : V F (v+g), enlarged ψ z H (U.val*W) C.val X.val h := by
  let lift : M F v → V F (v+g) := fun B => ⟨B.val*C.val,mem_degreeLT.mpr (by
    rw [degree_eq_natDegree (B.property.1.mul C.property.1).ne_zero,
      B.property.1.natDegree_mul C.property.1,B.property.2,C.property.2,Nat.cast_lt]
    omega)⟩
  have hinj : Function.Injective lift := fun _ _ he =>
    Subtype.ext (mul_right_cancel₀ C.property.1.ne_zero
      (congrArg (fun B : V F (v+g) => B.val) he))
  have hn (U : M F Y) (X : V F (v+g)) :
      0 ≤ enlarged ψ z H (U.val*W) C.val X.val h :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ
    ((univ : Finset (M F Y)).filter (fun U => IsCoprime U.val (h*W))))
    (fun U _ _ => sum_nonneg fun X _ => hn U X))
  refine sum_le_sum fun U _ => ?_
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun X : V F (v+g) => enlarged ψ z H (U.val*W) C.val X.val h)
    (subset_univ (univ.image lift)) (fun X _ _ => hn U X)
  rw [sum_image hinj.injOn] at he
  refine le_trans (sum_le_sum fun B _ => ?_) he
  simp only [response,mul_assoc _ _ W]
  exact (point_le (U.property.1.mul hw) ψ z H B.val h).trans
    (enlarge_point (U.property.1.mul hw) hkz ψ H B.val h C)

def diag (ψ : AddChar F ℂ) (H L : ℕ) (P D C h : F[X]) : ℝ :=
  ∑ X : V F L, ∑ a ∈ solutions D C X.val, ∑ u ∈ solutions D a.val h,
    ‖weighted ψ H P D C X.val h a.val u.val‖^2

def cross (ψ : AddChar F ℂ) (H L : ℕ) (P R D C h : F[X]) : ℂ :=
  ∑ X : V F L, ∑ a ∈ solutions D C X.val, ∑ u ∈ solutions D a.val h,
    weighted ψ H P D C X.val h a.val u.val *
      conj (weighted ψ H R D C X.val h a.val u.val)

lemma split_pairs {ι : Type} (S : Finset ι) (z : ℕ) (h : F[X]) (f : ι → M F z → ℂ) :
    (∑ i ∈ S, ‖∑ P ∈ primes z h, f i P‖^2) =
      (∑ P ∈ primes z h, ∑ i ∈ S, ‖f i P‖^2) +
        (∑ p ∈ modPairs z h, ∑ i ∈ S, f i p.1 * conj (f i p.2)).re := by
  rw [split_square]
  congr 1
  apply congrArg Complex.re
  rw [modPairs,sum_filter,sum_product]
  refine sum_congr rfl fun P _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext R
  simp only [mem_erase,mem_filter,ne_comm,and_comm]

lemma split (ψ : AddChar F ℂ) (z H L : ℕ) (D C h : F[X]) :
    (∑ X : V F L, enlarged ψ z H D C X.val h) =
      (∑ P ∈ primes z h, diag ψ H L P.val D C h) +
      (∑ p ∈ modPairs z h, cross ψ H L p.1.val p.2.val D C h).re := by
  have he (X : V F L) (a : V F D.natDegree) :=
    split_pairs (solutions D a.val h) z h
      (fun u P => weighted ψ H P.val D C X.val h a.val u.val)
  unfold enlarged
  simp_rw [he,sum_add_distrib]
  congr 1
  · unfold diag
    rw [sum_comm (s := primes z h)]
    exact sum_congr rfl fun X _ => sum_comm
  · simp_rw [← Complex.re_sum]
    congr 1
    unfold cross
    rw [sum_comm (s := modPairs z h)]
    exact sum_congr rfl fun X _ => sum_comm

lemma diag_eq (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime C P)
    (hc : IsCoprime P h) (ψ : AddChar F ℂ) (H L : ℕ) :
    diag ψ H L P D C h =
      ∑ X : V F L, ∑ B ∈ solutions (P*D) C X.val,
        ∑ A ∈ solutions (P*D) B.val h, ‖kernel ψ H (P*D) A.val‖^2 := by
  unfold diag
  refine sum_congr rfl fun X _ => ?_
  refine sum_change (h := X.val) hp hd C (Or.inr hu)
    (fun a => ∑ u ∈ solutions D a h, ‖weighted ψ H P D C X.val h a u.val‖^2)
    (fun B => ∑ A ∈ solutions (P*D) B h, ‖kernel ψ H (P*D) A.val‖^2)
    (fun hn => (hn hu).elim) ?_
  intro B a hB ha
  rw [← solutions_congr ha,← diagonal_lift hp hd hc]
  simp_rw [weighted_eq hp hd hu hB ha]

lemma cross_eq (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (hpc : IsCoprime C P) (hrc : IsCoprime C R)
    (hph : IsCoprime P h) (hrh : IsCoprime R h)
    (ψ : AddChar F ℂ) (H L : ℕ) :
    cross ψ H L P R D C h =
      ∑ X : V F L, ∑ B ∈ solutions (P*R*D) C X.val,
        ∑ A ∈ solutions (P*R*D) B.val h,
          kernel ψ H (P*D) A.val * conj (kernel ψ H (R*D) A.val) := by
  unfold cross
  refine sum_congr rfl fun X _ => ?_
  have hu := hpc.mul_right hrc
  refine sum_change (h := X.val) (hp.mul hr) hd C (Or.inr hu)
    (fun a => ∑ u ∈ solutions D a h, weighted ψ H P D C X.val h a u.val *
      conj (weighted ψ H R D C X.val h a u.val))
    (fun B => ∑ A ∈ solutions (P*R*D) B h,
      kernel ψ H (P*D) A.val * conj (kernel ψ H (R*D) A.val))
    (fun hn => (hn hu).elim) ?_
  intro B a hB ha
  have hbP := (mul_dvd_mul_right (dvd_mul_right P R) D).trans hB
  have hbR := (mul_dvd_mul_right (dvd_mul_left R P) D).trans hB
  rw [← solutions_congr ha,← cross_lift hp hr hd hph hrh]
  simp_rw [weighted_eq hp hd hpc hbP ha,weighted_eq hr hd hrc hbR ha]

lemma short_count (hm : N.Monic) (hψ : ψ ≠ 1) (hb : b+L = N.natDegree)
    (B C : F[X]) :
    (∑ X : V F L, if N ∣ B*C-X.val then (1:ℂ) else 0) =
      ((Fintype.card F:ℂ)^b)⁻¹ *
        ∑ ξ : V F b, residueChar F ψ N (C*ξ.val*B) := by
  have hq : (Fintype.card F:ℂ)^b ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [Gram.sum_small_box hm (by omega : L ≤ N.natDegree)]
  have he (ξ : V F b) : C*ξ.val*B = B*C*ξ.val := by ring
  simp_rw [he]
  rw [sum_V_residueChar_mul_eq_ite (show b ≤ N.natDegree by omega) hψ hm rfl,
    show N.natDegree-b = L by omega]
  split <;> simp [hq]

theorem complete (hm : N.Monic) (hψ : ψ ≠ 1) (hb : b+L = N.natDegree)
    (h C Δ : F[X]) :
    (∑ X : V F L, ∑ B ∈ solutions N C X.val, ∑ A ∈ solutions N B.val h,
      residueChar F ψ N (Δ*A.val)) =
      ((Fintype.card F:ℂ)^b)⁻¹ * ∑ ξ : V F b, determinant ψ N h Δ (C*ξ.val) := by
  unfold determinant solutions
  simp only [sum_filter]
  rw [sum_comm,sum_comm (s := (univ : Finset (V F b))),mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have he (X : V F L) (z : ℂ) :
      (if N ∣ B.val*C-X.val then z else 0) =
        (if N ∣ B.val*C-X.val then (1:ℂ) else 0) * z := by split <;> simp
  have he' (X : V F L) := he X (∑ A : V F N.natDegree,
    if N ∣ A.val*B.val-h then residueChar F ψ N (Δ*A.val) else 0)
  simp_rw [he']
  rw [← sum_mul,short_count hm hψ hb, mul_assoc]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun ξ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  split
  · rw [residueChar_add,mul_comm]
  · rw [mul_zero]

lemma commute_two {ι κ μ : Type} (I : Finset ι) (J : Finset κ) (K : Finset μ)
    (f : ι → κ → μ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f i j k) = ∑ j ∈ J, ∑ k ∈ K, ∑ i ∈ I, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

set_option maxHeartbeats 800000 in
theorem cross_complete (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (hpc : IsCoprime C P) (hrc : IsCoprime C R)
    (hph : IsCoprime P h) (hrh : IsCoprime R h)
    (hψ : ψ ≠ 1) (hb : b+L = (P*R*D).natDegree) (H : ℕ) :
    cross ψ H L P R D C h = ((Fintype.card F:ℂ)^b)⁻¹ *
      ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
        ∑ ξ : V F b, determinant ψ (P*R*D) h (delta P R t.val t'.val) (C*ξ.val) := by
  rw [cross_eq hp hr hd hpc hrc hph hrh]
  simp_rw [kernel_pair hp hr hd]
  simp_rw [commute_two _ (frequencies F H) (frequencies F H)]
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t' _ => ?_
  simp_rw [← mul_sum]
  rw [complete ((hp.mul hr).mul hd) hψ hb]
  ring

/- The erased set in split_square uses equality on an arbitrary index type. -/
lemma erase_ne {ι : Type} {s : Finset ι} {t t' : ι} (ht : t' ∈ s.erase t) : t' ≠ t :=
  (mem_erase.mp ht).1

set_option maxHeartbeats 800000 in
lemma kernel_l2 (hn : N.Monic) (hψ : ψ ≠ 1) (hs : H ≤ N.natDegree) :
    (∑ u : V F N.natDegree, ‖kernel ψ H N u.val‖^2) ≤
      (Fintype.card F:ℝ)^(N.natDegree+H) := by
  let f := fun (u : V F N.natDegree) (t : V F H) =>
    ψ (-(t.val.coeff (H-1))) * residueChar F ψ N (t.val*u.val)
  have hunit (u : V F N.natDegree) (t : V F H) : ‖f u t‖^2 = 1 := by
    unfold f
    rw [norm_mul,residueChar,norm_addChar_eq_one,norm_addChar_eq_one,one_mul,one_pow]
  have hpair (t t' : V F H) (hne : t' ≠ t) :
      (∑ u : V F N.natDegree, f u t * conj (f u t')) = 0 := by
    have hnd : ¬ N ∣ t.val-t'.val := by
      intro hd
      let lift : V F H → V F N.natDegree := fun x => ⟨x.val,mem_degreeLT.mpr
        ((mem_degreeLT.mp x.property).trans_le (by exact_mod_cast hs))⟩
      have he : lift t = lift t' := eq_of_mod hn hd
      exact hne (Subtype.ext (congrArg (fun u : V F N.natDegree => u.val) he.symm))
    have he (u : V F N.natDegree) : f u t * conj (f u t') =
        signs ψ t t' * residueChar F ψ N (u.val*(t.val-t'.val)) := by
      simp only [f,signs,map_mul,conj_residueChar]
      rw [show u.val*(t.val-t'.val) = t.val*u.val + -(t'.val*u.val) by ring,
        residueChar_add]
      ring
    simp_rw [he]
    rw [← mul_sum,sum_V_residueChar_eq_ite ψ hψ ⟨hn,rfl⟩,ite_eq_right hnd,mul_zero]
  change (∑ u : V F N.natDegree, ‖∑ t ∈ frequencies F H, f u t‖^2) ≤ _
  rw [split_square]
  refine le_trans (b := (Fintype.card F:ℝ)^(N.natDegree+H) + 0)
    (add_le_add ?_ ?_) (le_of_eq (add_zero _))
  swap
  · apply le_of_eq
    rw [← Complex.zero_re]
    apply congrArg Complex.re
    exact sum_eq_zero fun t _ => sum_eq_zero fun t' ht' => hpair t t' (erase_ne ht')
  simp only [hunit,sum_const,nsmul_eq_mul,card_univ,card_V,Nat.cast_pow,mul_one]
  rw [pow_add,mul_comm ((Fintype.card F:ℝ)^N.natDegree)]
  have hc := card_le_univ (frequencies F H)
  rw [card_V] at hc
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma count_short (hn : N.Monic) (C B : F[X]) (L : ℕ) :
    ((univ.filter (fun X : V F L => N ∣ B*C-X.val)).card : ℝ) ≤
      (Fintype.card F:ℝ)^(L-N.natDegree) := by
  have he (X : V F L) : N ∣ B*C-X.val ↔ N ∣ X.val-B*C := dvd_sub_comm
  simp_rw [he]
  exact_mod_cast card_V_dvd_sub_le hn.ne_zero (B*C) L

lemma diag_majorize (hn : N.Monic) (C h : F[X]) (L : ℕ) (f : F[X] → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ X : V F L, ∑ B ∈ solutions N C X.val, ∑ A ∈ solutions N B.val h, f A.val) ≤
      (Fintype.card F:ℝ)^(L-N.natDegree) *
        ∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ) * f A.val := by
  let g (B : F[X]) := ∑ A ∈ solutions N B h, f A.val
  have hg (B : F[X]) : 0 ≤ g B := sum_nonneg fun A _ => hf A.val
  have he : (∑ B : V F N.natDegree, g B.val) =
      ∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ) * f A.val := by
    unfold g solutions
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp_rw [mul_comm A.val]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [← he,mul_sum]
  change (∑ X : V F L, ∑ B ∈ (univ : Finset (V F N.natDegree)).filter
    (fun B => N ∣ B.val*C-X.val), g B.val) ≤ _
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun B _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_short hn C B.val L) (hg _)

lemma sum_content_real (hn : N.Monic) (f : F[X] → ℝ) :
    (∑ A : V F N.natDegree, f A.val) =
      ∑ G ∈ monicDivisors N,
        ∑ x ∈ (univ : Finset (V F (N/G).natDegree)).filter (fun x => IsCoprime x.val (N/G)),
          f (G*x.val) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  exact sum_by_content hn (fun x => (f x:ℂ))

lemma fiber_bound {G R x : F[X]} (hg : G.Monic) (hr : R.Monic)
    (hx : IsCoprime x R) (h : F[X]) :
    ((solutions (G*R) (G*x) h).card:ℝ) ≤
      if G ∣ h then (Fintype.card F:ℝ)^G.natDegree else 0 := by
  by_cases hh : G ∣ h
  · have he (y : V F (G*R).natDegree) :
        G*R ∣ y.val*(G*x)-h ↔ R ∣ y.val-(h/G)*polyModInv R x := by
      rw [show y.val*(G*x)-h = G*(y.val*x-h/G) by
        rw [mul_sub,EuclideanDomain.mul_div_cancel' hg.ne_zero hh]; ring,
        mul_dvd_mul_iff_left hg.ne_zero,solve_linear hx]
    rw [ite_eq_left hh,solutions]
    simp_rw [he]
    have ht := card_V_dvd_sub_le hr.ne_zero ((h/G)*polyModInv R x) (G*R).natDegree
    rw [show (G*R).natDegree-R.natDegree = G.natDegree by
      rw [hg.natDegree_mul hr,Nat.add_sub_cancel]] at ht
    exact_mod_cast ht
  · have he : solutions (G*R) (G*x) h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hs := (dvd_mul_right G R).trans (mem_filter.mp hy).2
      exact hh ((dvd_sub_right (dvd_mul_of_dvd_right (dvd_mul_right G x) y.val)).mp hs)
    rw [ite_eq_right hh,he,card_empty,Nat.cast_zero]

lemma layer_bound {G R : F[X]} (hg : G.Monic) (hr : R.Monic)
    (hψ : ψ ≠ 1) (hpn : P ∣ G*R) (hph : IsCoprime P h) (hz : H ≤ P.natDegree) :
    (∑ x ∈ (univ : Finset (V F R.natDegree)).filter (fun x => IsCoprime x.val R),
      ((solutions (G*R) (G*x.val) h).card:ℝ) * ‖kernel ψ H (G*R) (G*x.val)‖^2) ≤
      if G ∣ h then (Fintype.card F:ℝ)^((G*R).natDegree+H) else 0 := by
  apply (sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_right (fiber_bound hg hr (mem_filter.mp hx).2 h)
      (sq_nonneg ‖kernel ψ H (G*R) (G*x.val)‖))).trans
  by_cases hh : G ∣ h
  · have hc := hph.of_isCoprime_of_dvd_right hh
    have hs := hz.trans (natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hpn) hr.ne_zero)
    have he (x : V F R.natDegree) : kernel ψ H (G*R) (G*x.val) = kernel ψ H R x.val := by
      unfold kernel
      exact sum_congr rfl fun t _ => by
        rw [show t.val*(G*x.val) = G*(t.val*x.val) by ring,char_scale ψ hg hr]
    simp only [hh,ite_true,he,← mul_sum]
    rw [hg.natDegree_mul hr,add_assoc,pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (kernel_l2 hr hψ hs)
  · simp [hh]

lemma total_bound (hn : N.Monic) (hh : h ≠ 0) (hψ : ψ ≠ 1)
    (hpn : P ∣ N) (hph : IsCoprime P h) (hz : H ≤ P.natDegree) :
    (∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ) * ‖kernel ψ H N A.val‖^2) ≤
      ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(N.natDegree+H) := by
  rw [sum_content_real hn (fun A => ((solutions N A h).card:ℝ) * ‖kernel ψ H N A‖^2)]
  let K := (Fintype.card F:ℝ)^(N.natDegree+H)
  refine le_trans (b := ∑ G ∈ monicDivisors N, if G ∣ h then K else 0) ?_ ?_
  · refine sum_le_sum fun G hG => ?_
    have hg := ((mem_monicDivisors_iff hn.ne_zero).mp hG).1
    obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hn hG
    unfold K
    generalize N/G = R at hr he ⊢
    subst N
    exact layer_bound hg hr hψ hpn hph hz
  · have hs : (monicDivisors N).filter (fun G => G ∣ h) ⊆ monicDivisors h := by
      intro G hG
      obtain ⟨hg,hd⟩ := mem_filter.mp hG
      exact (mem_monicDivisors_iff hh).mpr ⟨((mem_monicDivisors_iff hn.ne_zero).mp hg).1,hd⟩
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by unfold K; positivity)

theorem diag_bound (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime C P)
    (hph : IsCoprime P h) (hh : h ≠ 0) (hψ : ψ ≠ 1)
    (hz : H ≤ P.natDegree) (hl : (P*D).natDegree ≤ L) :
    diag ψ H L P D C h ≤ ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(L+H) := by
  rw [diag_eq hp hd hu hph]
  apply (diag_majorize (hp.mul hd) C h L (fun x => ‖kernel ψ H (P*D) x‖^2)
    (fun _ => sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left
    (total_bound (hp.mul hd) hh hψ (dvd_mul_right P D) hph hz) (by positivity :
      0 ≤ (Fintype.card F:ℝ)^(L-(P*D).natDegree))).trans
  rw [mul_left_comm,← pow_add,← Nat.add_assoc,Nat.sub_add_cancel hl]

set_option maxHeartbeats 800000 in
lemma sum_cross {W : F[X]} (hw : W.Monic) (hψ : ψ ≠ 1)
    (hkz : k < z) {Y : ℕ} (hb : b+L = 2*z+Y+W.natDegree)
    (C : M F k) (h : F[X]) (H : ℕ) :
    (∑ U : M F Y, ∑ p ∈ modPairs z h,
       cross ψ H L p.1.val p.2.val (U.val*W) C.val h) =
      ((Fintype.card F:ℂ)^b)⁻¹ * off ψ z Y H b W h C := by
  rw [sum_comm,off,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  have he (U : M F Y) :
      cross ψ H L p.1.val p.2.val (U.val*W) C.val h =
        ((Fintype.card F:ℂ)^b)⁻¹ *
        ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
          ∑ ξ : V F b, determinant ψ (p.1.val*p.2.val*W*U.val) h
            (delta p.1.val p.2.val t.val t'.val) (C.val*ξ.val) := by
    have hd : b+L = (p.1.val*p.2.val*(U.val*W)).natDegree := by
      rw [(p.1.property.1.mul p.2.property.1).natDegree_mul (U.property.1.mul hw),
        p.1.property.1.natDegree_mul p.2.property.1,U.property.1.natDegree_mul hw,
        p.1.property.2,p.2.property.2,U.property.2]
      omega
    rw [cross_complete p.1.property.1 p.2.property.1 (U.property.1.mul hw)
      (short_unit hkz h₁ C) (short_unit hkz h₂ C)
      (mem_filter.mp h₁).2.2 (mem_filter.mp h₂).2.2 hψ hd]
    rw [mul_comm U.val W,← mul_assoc _ W U.val]
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  rw [commute_two]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  rw [← mul_sum,sum_comm]

lemma sum_diag {W : F[X]} (hw : W.Monic) (hh : h ≠ 0) (hψ : ψ ≠ 1)
    (hz : H ≤ z) (hkz : k < z) {Y : ℕ} (hv : z+Y+W.natDegree ≤ L) (C : M F k) :
    (∑ U : M F Y, ∑ P ∈ primes z h, diag ψ H L P.val (U.val*W) C.val h) ≤
      ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(z+Y+L+H) := by
  let K := ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(L+H)
  have he (U : M F Y) (P : M F z) (hp : P ∈ primes z h) :
      diag ψ H L P.val (U.val*W) C.val h ≤ K := by
    refine diag_bound P.property.1 (U.property.1.mul hw) (short_unit hkz hp C)
      (mem_filter.mp hp).2.2 hh hψ (by rwa [P.property.2]) ?_
    rw [P.property.1.natDegree_mul (U.property.1.mul hw),U.property.1.natDegree_mul hw,
      U.property.2,P.property.2]
    omega
  apply (sum_le_sum (fun U _ => sum_le_sum (he U))).trans
  simp only [sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow]
  have hc := card_le_univ (primes z h)
  rw [card_M] at hc
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ (Fintype.card F:ℝ)^Y * ((Fintype.card F:ℝ)^z * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hk)
        (by positivity)
    _ = _ := by unfold K; simp only [pow_add]; ring

theorem energy_bound {z Y H v g b k : ℕ} {W h : F[X]} (hw : W.Monic)
    (hh : h ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hH : 0 < H) (hz : H < z) (hg : k < g) (hkz : k < z)
    (hv : z+Y+W.natDegree ≤ v+g)
    (hb : b+v+g = 2*z+Y+W.natDegree) (C : M F k) :
    Dispersion.energy ψ z Y H v W h ≤
      ((monicDivisors h).card : ℝ) * (Fintype.card F:ℝ)^(z+Y+(v+g)+H) +
        ((Fintype.card F:ℝ)^b)⁻¹ * (off ψ z Y H b W h C).re := by
  have hle := expand_energy (v := v) hw hg hkz ψ Y H h C
  simp_rw [split ψ z H (v+g)] at hle
  rw [sum_add_distrib,← Complex.re_sum,sum_cross hw hψ hkz (L := v+g)
    (by omega : b+(v+g) = 2*z+Y+W.natDegree) C h H] at hle
  apply hle.trans
  apply add_le_add (sum_diag hw hh hψ (le_of_lt hz) hkz hv C)
  have he : ((Fintype.card F:ℂ)^b)⁻¹ = (((Fintype.card F:ℝ)^b)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [he,Complex.re_ofReal_mul]

end FruitG1.CommonEnergy
end
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Tiling
namespace BreachPort
section
namespace FruitG1.Reduction

noncomputable def mesh (τ : ℝ) := min (τ/256) (1/1000)

noncomputable def edge (q : ℕ) : ℝ := if q = 625 then 2/5 else 3/7

lemma mesh_pos {τ : ℝ} (ht : 0 < τ) : 0 < mesh τ := by
  unfold mesh
  positivity

lemma edge_bounds (q : ℕ) : 2/5 ≤ edge q ∧ edge q ≤ 3/7 := by
  unfold edge
  split <;> norm_num

set_option maxHeartbeats 1200000 in
lemma center {q : ℕ} {τ ρ a b l e : ℝ} (ht : 0 < τ) (hρ : mesh τ ≤ ρ)
    (hab : a < b) (hsize : b-a ≤ mesh τ) (hsize' : e-l ≤ mesh τ)
    (hbl : b ≤ edge q + ρ) (hal : a ≤ l) (hl : 3/8-mesh τ ≤ l)
    (hmin : l ≤ 4*b-1) (hw : q = 625 → 1 ≤ 5*e-3*a) :
    17/50 ≤ a ∧ ∃ u v : ℝ, Region q u v ∧ u-τ/8 ≤ a ∧ b ≤ u+ρ ∧ v ≤ l+τ/8 := by
  have hm := mesh_pos ht
  have ht' : mesh τ ≤ τ/256 := min_le_left _ _
  have hm' : mesh τ ≤ 1/1000 := min_le_right _ _
  refine ⟨by linarith, ?_⟩
  by_cases hq : q = 625
  · have hw' := hw hq
    rw [show edge q = 2/5 by simp [edge, hq]] at hbl
    let u := min (2/5) (max a (6/17))
    have h1 : 6/17 ≤ u := le_min (by norm_num) (le_max_right _ _)
    have h2 : u ≤ 2/5 := min_le_left _ _
    have h3 : u ≤ a+2*mesh τ := by
      refine (min_le_right _ _).trans (max_le ?_ ?_) <;> linarith
    have h4 : b ≤ u+ρ := by
      rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (le_max_of_le_left (by linarith))
    refine ⟨u,(1+3*u)/5, ?_, by linarith, by linarith, by linarith⟩
    unfold Region
    rw [ite_eq_left hq]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [show edge q = 3/7 by simp [edge, hq]] at hbl
    let u := min (3/7) (max a (11/32))
    have h1 : 11/32 ≤ u := le_min (by norm_num) (le_max_right _ _)
    have h2 : u ≤ 3/7 := min_le_left _ _
    have h3 : u ≤ a+2*mesh τ := by
      refine (min_le_right _ _).trans (max_le ?_ ?_) <;> linarith
    have h4 : b ≤ u+ρ := by
      rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (le_max_of_le_left (by linarith))
    refine ⟨u, max u (3/8), ?_, by linarith, by linarith, max_le (by linarith) (by linarith)⟩
    unfold Region
    rw [ite_eq_right hq]
    exact ⟨by linarith, le_max_left _ _, max_le (by linarith) (by linarith),
      max_le (by linarith) (by linarith), le_max_right _ _⟩

lemma split_interval (P : ℝ → ℝ → Prop) {a b w : ℝ} (hab : a < b) (hw : 0 < w)
    (join : ∀ {x y z}, x < y → y < z → P x y → P y z → P x z)
    (small : ∀ {x y}, a ≤ x → x < y → y ≤ b → y-x ≤ w → P x y) : P a b := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b-a)/w)
  have hk' := (div_lt_iff₀ hw).mp hk
  suffices ∀ j : ℕ, ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → y-x ≤ j*w → P x y from
    this k a b le_rfl hab le_rfl hk'.le
  intro j
  induction j with
  | zero =>
    intro x y _ hxy _ hlen
    simp only [Nat.cast_zero, zero_mul] at hlen
    linarith
  | succ j ih =>
    intro x y hx hxy hy hlen
    rw [Nat.cast_succ] at hlen
    by_cases h : y-x ≤ w
    · exact small hx hxy hy h
    · have hm : x+w < y := by linarith
      have ht : x < x+w := by linarith
      exact join ht hm (small hx ht (hm.le.trans hy) (by linarith))
        (ih (x+w) y (hx.trans ht.le) hm hy (by linarith))

variable (P : ℝ → ℝ → ℝ → ℝ → Prop)

structure Tiles (P : ℝ → ℝ → ℝ → ℝ → Prop) where
  symm : ∀ {a b l e : ℝ}, P a b l e → P l e a b
  join : ∀ {a x b l e : ℝ}, a < x → x < b → P a x l e → P x b l e → P a b l e

theorem Tiles.second {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {a b l x e : ℝ} (hl : l < x) (he : x < e)
    (hp : P a b l x) (hp' : P a b x e) : P a b l e :=
  t.symm (t.join hl he (t.symm hp) (t.symm hp'))

def LocalBoxes (P : ℝ → ℝ → ℝ → ℝ → Prop) (A B L E w : ℝ) : Prop :=
  ∀ {a b l e : ℝ}, A ≤ a → a < b → b ≤ B →
    L ≤ l → l < e → e ≤ E → a ≤ l → b ≤ e →
    b-a ≤ w → e-l ≤ w → P a b l e

lemma off_diag {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {A B L E w : ℝ} (ht : 0 < w) (localBox : LocalBoxes P A B L E w)
    {a b l e : ℝ} (ha : A ≤ a) (hab : a < b) (hb : b ≤ B)
    (hl : L ≤ l) (hle : l < e) (he : e ≤ E) (hbl : b ≤ l) :
    P a b l e := by
  refine split_interval (fun x y => P x y l e) hab ht
    (fun h₁ h₂ => t.join h₁ h₂) ?_
  intro x y hx hxy hy hsize
  refine split_interval (P x y) hle ht (fun h₁ h₂ => t.second h₁ h₂) ?_
  intro z w hz hzw hw hsize'
  have hyz := hy.trans (hbl.trans hz)
  exact localBox (ha.trans hx) hxy (hy.trans hb) (hl.trans hz) hzw (hw.trans he)
    (hxy.le.trans hyz) (hyz.trans hzw.le) hsize hsize'

lemma tiled_square {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {A B L E w : ℝ} (ht : 0 < w) (localBox : LocalBoxes P A B L E w)
    {a b : ℝ} (ha : A ≤ a) (hab : a < b) (hb : b ≤ B)
    (ha' : L ≤ a) (hb' : b ≤ E) : P a b a b := by
  refine split_interval (fun x y => a ≤ x → y ≤ b → P x y x y) hab ht ?_ ?_
    le_rfl le_rfl
  · intro x y z hxy hyz h₁ h₂ hx hz
    have h := off_diag t ht localBox (ha.trans hx) hxy (hyz.le.trans (hz.trans hb))
      (ha'.trans (hx.trans hxy.le)) hyz (hz.trans hb') le_rfl
    exact t.join hxy hyz (t.second hxy hyz (h₁ hx (hyz.le.trans hz)) h)
      (t.second hxy hyz (t.symm h) (h₂ (hx.trans hxy.le) hz))
  · intro x y hx hxy hy hsize _ _
    exact localBox (ha.trans hx) hxy (hy.trans hb) (ha'.trans hx) hxy
      (hy.trans hb') le_rfl le_rfl hsize hsize

theorem tiled_middle {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {τ ρ : ℝ} {q : ℕ} (ht : 0 < τ) (localBox : LocalBoxes P (1/3) (edge q+ρ) (3/8-mesh τ) (19/40) (mesh τ))
    (row : P (1/3) (3/8-mesh τ) (1/3) (19/40))
    (hρ : mesh τ ≤ ρ) (hcap : edge q+ρ ≤ 19/40)
    (top : edge q+ρ < 19/40 → P (edge q+ρ) (19/40) (edge q+ρ) (19/40)) :
    P (1/3) (19/40) (1/3) (19/40) := by
  have hm := mesh_pos ht
  have hm' : mesh τ ≤ 1/1000 := min_le_right _ _
  obtain ⟨hc,hc'⟩ := edge_bounds q
  have hL : 1/3 < 3/8-mesh τ := by linarith
  have hH : 3/8-mesh τ < edge q+ρ := by linarith
  have hT := lt_of_lt_of_le hH hcap
  have ll := off_diag t (mesh_pos ht) localBox (a:=1/3) le_rfl hL hH.le le_rfl hT le_rfl le_rfl
  refine t.join hL hT row (t.symm (t.join hL hT ll ?_))
  have hh := tiled_square t (mesh_pos ht) localBox hL.le hH le_rfl le_rfl hcap
  rcases hcap.eq_or_lt with hK | hK
  · rwa [hK] at hh
  · have hk := off_diag t (mesh_pos ht) localBox hL.le hH le_rfl hH.le hK le_rfl le_rfl
    exact t.join hH hK (t.second hH hK hh hk) (t.second hH hK (t.symm hk) (top hK))

end FruitG1.Reduction
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Geometry
namespace BreachPort
section
open scoped Classical Polynomial
open Polynomial Filter

namespace FruitG1.Reduction

lemma Region.bounds {q : ℕ} {u v : ℝ} (hr : Region q u v) :
    1/3 ≤ u ∧ u ≤ 3/7 ∧ u ≤ v ∧ v ≤ 7/15 := by
  obtain ⟨h1, h2, _, h3, _⟩ := hr
  exact ⟨h1, by linarith, h2, by linarith⟩

lemma Region.five {u v : ℝ} (hr : Region 625 u v) : u ≤ 2/5 := by
  have h5 : 1 ≤ 5*v-3*u := by simpa [Region] using hr.2.2.2.2
  linarith [hr.2.2.2.1]

lemma lift_length {τ θ v : ℝ} {n N m : ℕ}
    (hθ : 0 < θ) (hτ : 16*θ ≤ τ) (hn : 1 ≤ θ*n)
    (hN : 0 < N) (hNn : n ≤ 2*N) (hm : m ≤ N)
    (hv : 0 ≤ v) (hlo : -(τ/4)*(n:ℝ) ≤ (1-v)*N-m) :
    ∃ j : ℕ, (j = 0 ∨ 4*θ*n ≤ (j:ℝ)) ∧ m+j ≤ N ∧
      |1-((m+j:ℕ):ℝ)/N-v| ≤ τ := by
  let x := (1-v)*N-m
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNnr : (n:ℝ) ≤ 2*N := by exact_mod_cast hNn
  have ht : 0 ≤ τ := by linarith
  have ht' := mul_le_mul_of_nonneg_left hNnr ht
  have ht'' := mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg n)
  have hh (j : ℕ) (hj : |x-j| ≤ τ*N) : |1-((m+j:ℕ):ℝ)/N-v| ≤ τ := by
    rw [show 1-((m+j:ℕ):ℝ)/N-v = (x-j)/N by
      dsimp only [x]
      push_cast
      field_simp
      <;> ring]
    rw [abs_div, abs_of_pos hNr]
    exact (div_le_iff₀ hNr).mpr hj
  by_cases hx : x ≤ 5*θ*n
  · refine ⟨0, Or.inl rfl, hm, hh _ ?_⟩
    change -(τ/4)*(n:ℝ) ≤ x at hlo
    rw [Nat.cast_zero, sub_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx0 : 0 ≤ x := by linarith
  have hle := Nat.floor_le hx0
  have hlt := Nat.lt_floor_add_one x
  refine ⟨⌊x⌋₊, Or.inr (by linarith), ?_, hh _ (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  have hvN := mul_nonneg hv hNr.le
  dsimp only [x] at hle
  exact_mod_cast (show (m:ℝ)+⌊x⌋₊ ≤ N by linarith)

set_option maxHeartbeats 1500000 in
lemma perturbed_room {q : ℕ} {τ ρ θ a b l e u v : ℝ}
    (hθ : 0 < θ) (hθs : θ ≤ 1/1000) (ht : 64*θ ≤ τ)
    (hb : b ≤ 19/40) (hl : 37/100 ≤ l) (he : e ≤ 19/40)
    (hr : Region q u v)
    (hρ : ρ ≤ 1/10) (hrτ : 2*θ ≤ τ-ρ)
    (ha₀ : u-τ/8 ≤ a) (hb₀ : b ≤ u+ρ) (hl₀ : v ≤ l+τ/8)
    {n d₁ d₂ N d m : ℕ} (hn : 1 ≤ θ*(n:ℝ))
    (h₁ : (d₁:ℝ)/n ∈ Set.Ico l e) (h₂ : (d₂:ℝ)/n ∈ Set.Ico a b)
    (hN : N ≤ n) (hN' : (n:ℝ) ≤ N + θ*n)
    (hd : d ≤ d₂) (hd' : (d₂:ℝ) ≤ d + θ*n)
    (hm : n-d₁ ≤ m) (hm' : (m:ℝ) ≤ ((n-d₁:ℕ):ℝ) + θ*n) :
    LiftRoom q τ θ n N m d := by
  have hn0 : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < θ*(n:ℝ)) hθ.le
  have hθn := mul_le_mul_of_nonneg_right hθs hn0.le
  have htn := mul_le_mul_of_nonneg_right ht hn0.le
  have hd₁ := (div_lt_iff₀ hn0).mp h₁.2
  have hd₂ := (div_lt_iff₀ hn0).mp h₂.2
  have hdn : d₁ ≤ n := by exact_mod_cast (show (d₁:ℝ) ≤ n by
    linarith [mul_le_mul_of_nonneg_right he hn0.le])
  rw [Nat.cast_sub hdn] at hm'
  have hm₀ : (n:ℝ)-d₁ ≤ m := by rw [← Nat.cast_sub hdn]; exact_mod_cast hm
  have hd₀ : (d:ℝ) ≤ d₂ := by exact_mod_cast hd
  have hN₀ : (N:ℝ) ≤ n := by exact_mod_cast hN
  have hdU := mul_le_mul_of_nonneg_right hb hn0.le
  have heU := mul_le_mul_of_nonneg_right he hn0.le
  have hlL := mul_le_mul_of_nonneg_right hl hn0.le
  have hdl := (le_div_iff₀ hn0).mp h₁.1
  have hda := (le_div_iff₀ hn0).mp h₂.1
  have hNpos : 0 < (N:ℝ) := by linarith
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hN2 : n ≤ 2*N := by exact_mod_cast (show (n:ℝ) ≤ 2*N by linarith)
  have hmN : m ≤ N := by exact_mod_cast (show (m:ℝ) ≤ N by linarith)
  have hdm : d < m := by exact_mod_cast (show (d:ℝ) < m by linarith)
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have h2 : 2*d ≤ N := by exact_mod_cast (show 2*(d:ℝ) ≤ N by linarith)
  obtain ⟨hu0, hu, huv, hv⟩ := hr.bounds
  have hv0 : 0 ≤ v := by linarith
  have hvL := mul_le_mul_of_nonneg_right hl₀ hn0.le
  have hlower : -(τ/4)*(n:ℝ) ≤ (1-v)*N-m := by
    linarith [mul_le_mul_of_nonneg_left hN₀ hv0]
  obtain ⟨j, hj, hmj, hvj⟩ := lift_length hθ (by linarith : 16*θ ≤ τ)
    hn hN0 hN2 hmN hv0 hlower
  refine ⟨h2, j, hj, hN0, hN, hN2, by omega, hmj, by omega, u, v, hr, ?_, hvj⟩
  have htN := mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ 2*N by linarith) (show 0 ≤ τ by linarith)
  have hud := mul_le_mul_of_nonneg_right (show u+ρ ≤ 1 by linarith) (sub_nonneg.mpr hN₀)
  have htt := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*N by linarith)
    (show 0 ≤ τ-ρ by linarith)
  have hrr := mul_le_mul_of_nonneg_right hrτ hn0.le
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
  constructor
  · linarith [mul_le_mul_of_nonneg_right ha₀ hn0.le,
      mul_le_mul_of_nonneg_left hN₀ (show 0 ≤ u by linarith)]
  · linarith [mul_le_mul_of_nonneg_right hb₀ hn0.le]

theorem ready_at (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {τ ρ δ a b l e u v : ℝ} (ht : 0 < τ) (hdlt : 0 < δ) (hρ : ρ ≤ 1/10) (hrτ : ρ < τ)
    (hb : b ≤ 19/40) (hl : 37/100 ≤ l) (he : e ≤ 19/40)
    (hr : Region (Fintype.card F) u v)
    (ha₀ : u-τ/8 ≤ a) (hb₀ : b ≤ u+ρ) (hl₀ : v ≤ l+τ/8) :
    Ready F τ δ a b l e := by
  let θ := min (1/1000) (min (δ/2) (min (τ/64) ((τ-ρ)/2)))
  have hθ : 0 < θ := by
    have := sub_pos.mpr hrτ
    unfold θ
    positivity
  have hlower : θ ≤ min (δ/2) (min (τ/64) ((τ-ρ)/2)) := min_le_right _ _
  have hsmall := hlower.trans (min_le_right _ _)
  have ht' : 64*θ ≤ τ := by linarith [hsmall.trans (min_le_left _ _)]
  have hd' : 2*θ ≤ δ := by linarith [hlower.trans (min_le_left _ _)]
  have hr' : 2*θ ≤ τ-ρ := by linarith [hsmall.trans (min_le_right _ _)]
  have hq : 3 ≤ Fintype.card F := by
    have := Nat.odd_iff.mp ho
    have := Fintype.one_lt_card (α := F)
    omega
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [small_on_lifts (τ := τ) ho hq hθ hd',
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/θ))]
    with n hn hn' s h hh hs d₁ d₂ h₁ h₂ N d m hN hN' hD hD' hm hm' Q T L
  have hn0 : 1 ≤ θ*(n:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hθ).mp hn'
  exact hn s h hh hs N m d (perturbed_room hθ (min_le_left _ _) ht' hb hl he hr
    hρ hr' ha₀ hb₀ hl₀ hn0 h₁ h₂ hN hN' hD hD' hm hm') Q (T*L)

end FruitG1.Reduction
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Band
namespace BreachPort
section
namespace FruitG1.Reduction

structure Estimates (F : Type) [Field F] [Fintype F] (τ δ : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop where
  row : ∀ {r : ℝ}, 1/3 < r → r < 3/8 → P (1/3) r (1/3) (19/40)
  minimal : ∀ {a b l e : ℝ}, 1/3 ≤ a → a < b → b < 3/8 → 1/3 ≤ l →
    l < e → e ≤ 19/40 → 4*b-1 < l → P a b l e
  wedge : Fintype.card F = 625 → ∀ {a b l e : ℝ}, 1/3 ≤ a → a < b → a ≤ l →
    b ≤ e → l < e → e ≤ 19/40 → 5*e-3*a < 1 → P a b l e
  diagonal : ∀ {a b l e : ℝ}, 1/3 ≤ a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    (ringChar F:ℝ)*e - ((ringChar F:ℝ)-2)*a < 1 → P a b l e
  products : ∀ {a b l e : ℝ}, 17/50 ≤ a → a < b → b ≤ 19/40 → 37/100 ≤ l →
    l < e → e ≤ 19/40 → Ready F τ δ a b l e → P a b l e
  upper : ∀ {a b l e : ℝ}, 2/5 < a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    3*a+4*l > 3 → 2*a+9*l > 5 → P a b l e

def Corner (P : ℝ → ℝ → ℝ → ℝ → Prop) (q p : ℕ) (ρ : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ {a b l e : ℝ}, edge q+ρ ≤ a → a < b → a ≤ l → b ≤ e →
    l < e → e ≤ 19/40 → b-a ≤ w → e-l ≤ w →
    2*a+9*l ≤ 5 → (q = 625 → 1 ≤ 5*e-3*a) →
    1 ≤ (p:ℝ)*e - ((p:ℝ)-2)*a → 1/40 ≤ (p:ℝ)*(l-b) → P a b l e

noncomputable def maxWidth (q : ℕ) : ℝ := if q = 625 then 6/185 else 2/77

lemma maxWidth_bounds (q : ℕ) : 1/50 < maxWidth q ∧ maxWidth q < 1/25 := by
  unfold maxWidth
  split <;> norm_num

lemma edge_maxWidth (q : ℕ) : edge q+maxWidth q = if q = 625 then 16/37 else 5/11 := by
  unfold maxWidth edge
  split <;> norm_num

noncomputable def critical (q p : ℕ) : ℝ :=
  min (maxWidth q) (max 0 ((5*(p:ℝ)-9)/(11*(p:ℝ)-18)-edge q))

lemma critical_bounds (q p : ℕ) : 0 ≤ critical q p ∧ critical q p < 1/25 := by
  obtain ⟨hl,hu⟩ := maxWidth_bounds q
  exact ⟨le_min (by linarith) (le_max_left _ _), lt_of_le_of_lt (min_le_left _ _) hu⟩

lemma critical_three {q : ℕ} (hq : q ≠ 625) : critical q 3 = 0 := by
  norm_num [critical, maxWidth, edge, hq]

lemma critical_five {q : ℕ} (hq : q ≠ 625) : critical q 5 = 1/259 := by
  norm_num [critical, maxWidth, edge, hq]

lemma critical_625 : critical 625 5 = 6/185 := by
  norm_num [critical, maxWidth, edge]

lemma odd_char_lower (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F)) :
    3 ≤ ringChar F := by
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have h2 := hp.two_le
  by_contra! h
  have heq : ringChar F = 2 := by omega
  have hd := (FiniteField.even_card_iff_char_two (F := F)).mp heq
  have := Nat.odd_iff.mp ho
  omega

lemma corner_large {ρ : ℝ} {q p : ℕ} (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hρ : maxWidth q < ρ) : Corner P q p ρ := by
  refine ⟨(ρ-maxWidth q)/2, by linarith, ?_⟩
  intro a b l e ha hab hal hbe hle he hsize hsize' h9 hw
  have hc := edge_maxWidth q
  by_cases hq : q = 625
  · rw [ite_eq_left hq] at hc
    linarith [hw hq]
  · rw [ite_eq_right hq] at hc
    linarith

lemma corner_empty {ρ : ℝ} {q p : ℕ} (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hp : 3 ≤ p) (hρ : critical q p < ρ) : Corner P q p ρ := by
  rcases lt_or_ge (maxWidth q) ρ with h | h
  · exact corner_large P h
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hx : (5*(p:ℝ)-9)/(11*(p:ℝ)-18) < edge q+ρ := by
    have hx := (min_lt_iff.mp hρ).resolve_left (not_lt.mpr h)
    linarith [(max_lt_iff.mp hx).2]
  have hi := (div_lt_iff₀ (show (0:ℝ) < 11*(p:ℝ)-18 by linarith)).mp hx
  let w := ((edge q+ρ)*(11*(p:ℝ)-18)-(5*(p:ℝ)-9))/(18*p)
  have hw : 0 < w := div_pos (sub_pos.mpr hi) (by positivity)
  refine ⟨w, hw, ?_⟩
  intro a b l e ha hab hal hbe hle he hsize hsize' h9 _ hd _
  have hs := (le_div_iff₀ (show (0:ℝ) < 18*(p:ℝ) by positivity)).mp hsize'
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 11*(p:ℝ)-18 by linarith),
    mul_le_mul_of_nonneg_left h9 hp0.le]

lemma corner_wide {τ : ℝ} (q p : ℕ) (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hp : 3 ≤ p) (ht : critical q p < τ) :
    ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P q p ρ := by
  obtain ⟨hl, hh⟩ := critical_bounds q p
  let ρ := min ((τ+critical q p)/2) (1/25)
  have hρ : critical q p < ρ := lt_min (by linarith) hh
  have hρ' : ρ < τ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨ρ, ?_, hρ', min_le_right _ _, corner_empty P hp hρ⟩
  exact le_min (by linarith [show mesh τ ≤ τ/256 from min_le_left _ _])
    (by linarith [show mesh τ ≤ 1/1000 from min_le_right _ _])

variable {F : Type} [Field F] [Fintype F] {P : ℝ → ℝ → ℝ → ℝ → Prop} {τ δ ρ : ℝ}

lemma Estimates.lower (H : Estimates F τ δ P) (ho : Odd (Fintype.card F))
    (ht : 0 < τ) (hd : 0 < δ) (hmρ : mesh τ ≤ ρ) (hρ : ρ < τ) (hρ' : ρ ≤ 1/25) :
    LocalBoxes P (1/3) (edge (Fintype.card F)+ρ) (3/8-mesh τ) (19/40) (mesh τ) := by
  intro a b l e ha hab hb hl hle he hal hbe hsize hsize'
  have hw : mesh τ ≤ 1/1000 := min_le_right _ _
  have hl' : 37/100 ≤ l := by linarith
  by_cases hmin : 4*b-1 < l
  · exact H.minimal ha hab (by linarith) (by linarith) hle he hmin
  by_cases h5 : Fintype.card F = 625 ∧ 5*e-3*a < 1
  · exact H.wedge h5.1 ha hab hal hbe hle he h5.2
  obtain ⟨ha', u, v, hr, hau, hbu, hlv⟩ := center ht hmρ hab hsize hsize' hb hal hl
    (le_of_not_gt hmin) (fun hq => le_of_not_gt fun hw' => h5 ⟨hq, hw'⟩)
  exact H.products ha' hab (hbe.trans he) hl' hle he
    (ready_at F ho ht hd (by linarith : ρ ≤ 1/10) hρ (hbe.trans he) hl' he hr hau hbu hlv)

lemma Estimates.top (H : Estimates F τ δ P) (t : Tiles P)
    (ho : Odd (Fintype.card F)) (hp : 0 < ρ) (hcorner : Corner P (Fintype.card F) (ringChar F) ρ)
    (hcap : edge (Fintype.card F)+ρ < 19/40) :
    P (edge (Fintype.card F)+ρ) (19/40) (edge (Fintype.card F)+ρ) (19/40) := by
  obtain ⟨w, hw, hrect⟩ := hcorner
  have h3 : (3:ℝ) ≤ ringChar F := by exact_mod_cast odd_char_lower F ho
  have hpos : (0:ℝ) < ringChar F := by linarith
  have hw' : 0 < min w (1 / (80 * (ringChar F:ℝ))) := by positivity
  refine tiled_square t hw' (A:=edge (Fintype.card F)+ρ) (B:=19/40)
    (L:=edge (Fintype.card F)+ρ) (E:=19/40) ?_ le_rfl hcap le_rfl le_rfl le_rfl
  intro a b l e ha hab hb hl hle he hal hbe hsize hsize'
  have h : 2/5 < a := by linarith [(edge_bounds (Fintype.card F)).1]
  by_cases h9 : 5 < 2*a+9*l
  · exact H.upper h hab hal hbe hle he (by linarith) h9
  by_cases h5 : Fintype.card F = 625 ∧ 5*e-3*a < 1
  · exact H.wedge h5.1 (by linarith) hab hal hbe hle he h5.2
  by_cases hd : (ringChar F:ℝ)*e - ((ringChar F:ℝ)-2)*a < 1
  · exact H.diagonal (by linarith) hab hal hbe hle he hd
  obtain ⟨hw₁, hw₂⟩ := le_min_iff.mp hsize
  obtain ⟨hw₃, hw₄⟩ := le_min_iff.mp hsize'
  refine hrect ha hab hal hbe hle he hw₁ hw₃ (le_of_not_gt h9)
    (fun hq => le_of_not_gt fun hw₅ => h5 ⟨hq, hw₅⟩) (le_of_not_gt hd) ?_
  have hp' : (0:ℝ) < 80*(ringChar F:ℝ) := by positivity
  linarith [(le_div_iff₀ hp').mp hw₂, (le_div_iff₀ hp').mp hw₄]

theorem Estimates.band (H : Estimates F τ δ P) (t : Tiles P) (ho : Odd (Fintype.card F))
    (ht : 0 < τ) (hd : 0 < δ)
    (hc : ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P (Fintype.card F) (ringChar F) ρ) :
    P (1/3) (19/40) (1/3) (19/40) := by
  obtain ⟨ρ, hmρ, hρ, hρ', hcorner⟩ := hc
  have hw : mesh τ ≤ 1/1000 := min_le_right _ _
  have hw' := mesh_pos ht
  refine tiled_middle t ht (H.lower ho ht hd hmρ hρ hρ')
    (H.row (by linarith) (by linarith)) hmρ ?_ (H.top t ho (hw'.trans_le hmρ) hcorner)
  linarith [(edge_bounds (Fintype.card F)).2]

end FruitG1.Reduction
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Angular
namespace BreachPort
section
open scoped Classical Polynomial
open Polynomial
open FruitG1.Average

namespace FruitG1.Collapse

def Upper (F : Type) [Field F] [Fintype F] (w : ℝ) : Prop :=
  ∀ {a b l e : ℝ}, 3/7 < a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    b-a ≤ w → e-l ≤ w → 2*a+9*l ≤ 5 → 1/40 ≤ (ringChar F:ℝ)*(l-b) →
    ∃ r : ℝ, 0 < r ∧ 4*r < 1+a ∧ r+2*b < 1 ∧ MeanReady F r a b l e

end FruitG1.Collapse

namespace FruitG1.Reduction

variable {F : Type} [Field F] [Fintype F] {τ ρ : ℝ}
  {P : ℝ → ℝ → ℝ → ℝ → Prop}

def LowFive (P : ℝ → ℝ → ℝ → ℝ → Prop) (ρ : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ {a b l e : ℝ}, 2/5+ρ ≤ a → a ≤ 3/7 →
    a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 → b-a ≤ w → e-l ≤ w →
    2*a+9*l ≤ 5 → 1 ≤ 5*e-3*a → 1/200 ≤ l-b → P a b l e

def MeanTransfer (F : Type) [Field F] [Fintype F] (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ {a b l e : ℝ}, 2/5 < a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    ∀ {r : ℝ}, 0 < r → 4*r < 1+a → r+2*b < 1 → MeanReady F r a b l e → P a b l e

lemma field_char_five (hq : Fintype.card F = 625) : ringChar F = 5 := by
  have hp := CharP.char_is_prime F (ringChar F)
  have hord : addOrderOf (1:F) = ringChar F :=
    CharP.eq F (CharP.addOrderOf_one F) inferInstance
  have hdiv : ringChar F ∣ Fintype.card F := by rw [← hord]; exact addOrderOf_dvd_card
  rw [hq,show 625 = 5^4 by norm_num] at hdiv
  exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp
    (hp.dvd_of_dvd_pow hdiv)).resolve_left hp.ne_one

theorem corner_by_mean (tr : MeanTransfer F P) (hρ : 0 < ρ)
    (hc : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w)
    (hf : Fintype.card F = 625 → LowFive P ρ) :
    Corner P (Fintype.card F) (ringChar F) ρ := by
  obtain ⟨w,hw,hh⟩ := hc
  have hlow : ∃ u : ℝ, 0 < u ∧ (Fintype.card F = 625 →
      ∀ {a b l e : ℝ}, 2/5+ρ ≤ a → a ≤ 3/7 → a < b → a ≤ l → b ≤ e → l < e →
        e ≤ 19/40 → b-a ≤ u → e-l ≤ u → 2*a+9*l ≤ 5 → 1 ≤ 5*e-3*a →
        1/200 ≤ l-b → P a b l e) := by
    by_cases hq : Fintype.card F = 625
    · obtain ⟨u,hu,H⟩ := hf hq
      exact ⟨u,hu,fun _ => H⟩
    · exact ⟨1,zero_lt_one,fun he => (hq he).elim⟩
  obtain ⟨u,hu,hlow⟩ := hlow
  refine ⟨min w u,lt_min hw hu,?_⟩
  intro a b l e ha hab hal hbe hle he hb hl h9 h5 _ hg
  rcases lt_or_ge (3/7:ℝ) a with ha'|ha'
  · obtain ⟨r,hr,hr4,hr2,hm⟩ := hh ha' hab hal hbe hle he
      (hb.trans (min_le_left _ _)) (hl.trans (min_le_left _ _)) h9 hg
    exact tr (by linarith only [ha']) hab hal hbe hle he hr hr4 hr2 hm
  have hq : Fintype.card F = 625 := by
    by_contra hn
    rw [edge,if_neg hn] at ha
    linarith
  rw [edge,if_pos hq] at ha
  rw [field_char_five hq,Nat.cast_ofNat] at hg
  exact hlow hq ha ha' hab hal hbe hle he
    (hb.trans (min_le_right _ _)) (hl.trans (min_le_right _ _)) h9 (h5 hq) (by linarith)

theorem angular (tr : MeanTransfer F P)
    (hc : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w)
    (ht : 0 < τ) (hf : Fintype.card F = 625 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/35 → LowFive P ρ) :
    ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P (Fintype.card F) (ringChar F) ρ := by
  have hm := mesh_pos ht
  have h₁ : mesh τ ≤ τ/256 := min_le_left _ _
  have h₂ : mesh τ ≤ 1/1000 := min_le_right _ _
  exact ⟨mesh τ,le_rfl,by linarith,by linarith,
    corner_by_mean tr hm hc (fun hq => hf hq _ hm (by linarith))⟩

theorem angular_open (tr : MeanTransfer F P)
    (hc : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w)
    (ht : 1/35 < τ) :
    ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P (Fintype.card F) (ringChar F) ρ := by
  let ρ := min ((τ+1/35)/2) (1/25)
  have hρ : 1/35 < ρ := lt_min (by linarith) (by norm_num)
  have hm : mesh τ ≤ 1/1000 := min_le_right _ _
  refine ⟨ρ,by linarith,lt_of_le_of_lt (min_le_left _ _) (by linarith),min_le_right _ _,
    corner_by_mean tr (by linarith) hc ?_⟩
  intro _
  refine ⟨1,zero_lt_one,?_⟩
  intro a b l e ha ha'
  exfalso
  linarith only [ha,ha',hρ]

end FruitG1.Reduction
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Balanced
namespace BreachPort
section
/- The content and the representatives use the polynomial conventions
   of FruitG1.Selberg.Fibers and DswFourMarginReflectionRectangle.Closure04
   in CGandGameEngineLearner/goldbach-proofs, Apache License 2.0. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Selberg

namespace FruitG1.Balanced
noncomputable section

variable {F : Type} [Field F] [Fintype F] {z c : ℕ}

def pairs (c : ℕ) (S : Finset (M F z)) (W T : F[X]) : Finset (M F c × M F z) :=
  (univ ×ˢ S).filter fun i => IsCoprime (i.2.val * W) (T * i.1.val)

def samples (c : ℕ) (S : Finset (M F z)) (W T h G : F[X]) : Finset (M F c × M F z) :=
  (pairs c S W T).filter fun i => content (T * i.1.val) h = G

def modulus (T G : F[X]) (i : M F c × M F z) := (T * i.1.val) / G

def residue (W T h G : F[X]) (i : M F c × M F z) :=
  let Q := modulus T G i
  Polynomial.modByMonic (-(h/G) * polyModInv Q (i.2.val * W)) Q

variable {S : Finset (M F z)} {W T h G : F[X]} {i j : M F c × M F z}

omit [Fintype F] in
lemma content_divisor (ht : T.Monic) (hh : h ≠ 0) (C : M F c) :
    content (T*C.val) h ∈ monicDivisors h := by
  obtain ⟨hG,hdiv,_⟩ := content_spec (ht.mul C.property.1) h
  exact (mem_monicDivisors_iff hh).mpr
    ⟨((mem_monicDivisors_iff (ht.mul C.property.1).ne_zero).mp hG).1,hdiv⟩

lemma sample_data (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    G.Monic ∧ (modulus T G i).Monic ∧ G * modulus T G i = T * i.1.val ∧
      G * (h/G) = h ∧ IsCoprime (h/G) (modulus T G i) ∧
      IsCoprime (i.2.val * W) (G * modulus T G i) ∧
      G.natDegree + (modulus T G i).natDegree = T.natDegree + c := by
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  have hb := ht.mul i.1.property.1
  obtain ⟨hG,hGh,u,v,huv⟩ := content_spec hb h
  rw [he] at hG hGh huv
  have hg := ((mem_monicDivisors_iff hb.ne_zero).mp hG).1
  obtain ⟨hq,hprod,_⟩ := div_monic_of_mem_monicDivisors hb hG
  have hp : G * (h/G) = h := EuclideanDomain.mul_div_cancel' hg.ne_zero hGh
  refine ⟨hg,hq,hprod,hp,⟨u,v,?_⟩,?_,?_⟩
  · apply mul_left_cancel₀ hg.ne_zero
    change G*(u*(h/G)+v*((T*i.1.val)/G)) = G*1
    linear_combination u * hp + v * hprod - huv
  · unfold modulus
    rw [hprod]
    exact (mem_filter.mp hi').2
  · unfold modulus
    rw [← hg.natDegree_mul hq,hprod,ht.natDegree_mul i.1.property.1,i.1.property.2]

lemma sample_modulus (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    modulus T G i ∈ dswM F (T.natDegree+c-G.natDegree) := by
  obtain ⟨_,hq,_,_,_,_,hd⟩ := sample_data ht hi
  exact mem_dswM_iff.mpr ⟨hq, by omega⟩

lemma same_modulus (ht : T.Monic) (hi : i ∈ samples c S W T h G)
    (hj : j ∈ samples c S W T h G) (he : modulus T G i = modulus T G j) :
    i.1 = j.1 := by
  have hi' := (sample_data ht hi).2.2.1
  have hj' := (sample_data ht hj).2.2.1
  rw [he,hj'] at hi'
  exact Subtype.ext (mul_left_cancel₀ ht.ne_zero hi'.symm)

lemma sample_size (ht : T.Monic) :
    ((samples c S W T h G).card : ℝ) ≤
      (Fintype.card F:ℝ)^(T.natDegree+c-G.natDegree+z) := by
  let d := T.natDegree+c-G.natDegree
  have hcard : (dswM F d).card = (Fintype.card F)^d := by
    rw [← card_M, ← card_univ]
    refine card_bij (fun A hA => (⟨A,mem_dswM_iff.mp hA⟩ : M F d))
      (fun _ _ => mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he) ?_
    exact fun P _ => ⟨P.val,mem_dswM_iff.mpr P.property,rfl⟩
  have hle : (samples c S W T h G).card ≤
      (dswM F d ×ˢ (univ : Finset (M F z))).card := by
    refine card_le_card_of_injOn (fun i => (modulus T G i,i.2))
      (fun i hi => mem_product.mpr ⟨sample_modulus ht hi,mem_univ _⟩) ?_
    intro i hi j hj he
    have hs := congrArg Prod.snd he
    exact Prod.ext (same_modulus ht hi hj (congrArg Prod.fst he)) hs
  rw [card_product,hcard,card_univ,card_M,← pow_add] at hle
  exact_mod_cast hle

lemma residue_relation (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    modulus T G i ∣ (i.2.val * W) * residue W T h G i + h/G := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := sample_data ht hi
  let Q := modulus T G i
  let R := i.2.val * W
  let g := h/G
  let w := residue W T h G i
  have hr : IsCoprime R Q := (IsCoprime.mul_right_iff.mp hc).2
  have hw : Q ∣ w - (-g * polyModInv Q R) := dvd_modByMonic_sub _ _
  change Q ∣ R*w + g
  rw [show R*w + g = R*(w-(-g*polyModInv Q R)) - g*(R*polyModInv Q R-1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hw _)
    (dvd_mul_of_dvd_right (dvd_mul_polyModInv_sub_one hr) _)

lemma residue_unit (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    IsCoprime (residue W T h G i) (modulus T G i) := by
  obtain ⟨_,_,_,_,⟨a,b,hab⟩,_,_⟩ := sample_data ht hi
  obtain ⟨t,ht'⟩ := residue_relation ht hi
  exact ⟨-a*(i.2.val * W),b+a*t,by linear_combination hab - a * ht'⟩

lemma residue_mem (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    residue W T h G i ∈ dswV F (T.natDegree+c-G.natDegree) := by
  obtain ⟨hm,hd⟩ := mem_dswM_iff.mp (sample_modulus ht hi)
  apply mem_dswV_iff.mpr
  apply mem_degreeLT.mpr
  rw [← hd, ← degree_eq_natDegree hm.ne_zero]
  exact degree_modByMonic_lt _ hm

lemma sample_inj (ht : T.Monic) (hz : z < T.natDegree+c-G.natDegree)
    (hi : i ∈ samples c S W T h G) (hj : j ∈ samples c S W T h G)
    (he : modulus T G i = modulus T G j) (hw : residue W T h G i = residue W T h G j) :
    i = j := by
  obtain ⟨hm,hd⟩ := mem_dswM_iff.mp (sample_modulus ht hi)
  have hc := (sample_data ht hi).2.2.2.2.2.1
  have hW := (IsCoprime.mul_left_iff.mp (IsCoprime.mul_right_iff.mp hc).2).2
  have hj' := residue_relation ht hj
  rw [← he,← hw] at hj'
  have hsub := dvd_sub (residue_relation ht hi) hj'
  rw [add_sub_add_right_eq_sub,← sub_mul,← sub_mul,mul_assoc] at hsub
  have hdvd := (hW.mul_left (residue_unit ht hi)).symm.dvd_of_dvd_mul_right hsub
  have heq := modByMonic_eq_of_dvd_sub hm hdvd
  have hdeg (P : M F z) : P.val.degree < (modulus T G i).degree := by
    rw [degree_eq_natDegree P.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,
      P.property.2,hd,Nat.cast_lt]
    exact hz
  rw [(modByMonic_eq_self_iff hm).mpr (hdeg i.2),
    (modByMonic_eq_self_iff hm).mpr (hdeg j.2)] at heq
  exact Prod.ext (same_modulus ht hi hj he) (Subtype.ext heq)

end
end FruitG1.Balanced
end

section
/- The input below is the statement of DswStepRoughFourthMoment in
   CGandGameEngineLearner/goldbach-proofs, Apache License 2.0.
   Du, Shen and Wang, Theorem 6.2(i). We use a singleton degree type
   and the zero auxiliary frequency. -/

open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin UniqueFactorizationMonoid
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Dispersion

namespace FruitG1.Balanced
noncomputable section

def Input : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((HMod.hMod x c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ (V H).erase 0,
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)

variable {F : Type} [Field F] [Fintype F]

def den (F : Type) [Field F] [Fintype F] (Y : ℕ) : Finset F[X] :=
  (dswM F Y).filter fun A =>
    Squarefree A ∧ (normalizedFactors A).map natDegree = {Y}

def inverses (d : ℕ) (Q A : F[X]) : Finset F[X] :=
  (dswV F d).filter fun x => Q ∣ A*x-1

def units (d : ℕ) (Q : F[X]) : Finset F[X] :=
  (dswV F d).filter fun w => IsCoprime w Q

def phase (ψ : AddChar F ℂ) (Q x : F[X]) : ℂ :=
  ψ ((HMod.hMod x Q).coeff (Q.natDegree - 1))

def row (ψ : AddChar F ℂ) (Y H d : ℕ) (f : F[X] → ℂ) (slope : F) (u Q w : F[X]) : ℂ :=
  ∑ A ∈ den F Y, ∑ x ∈ inverses d Q A, ∑ t ∈ (dswV F H).erase 0,
    ((normalizedFactors A).map f).prod * ψ (slope*t.coeff (H-1)) *
      phase ψ Q (w*t*x) * phase ψ A (X^(Y-H)*u*t)

def Moment (ψ : AddChar F ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ Y H d : ℕ, 1 ≤ H → H ≤ Y → Y ≤ n → 1 ≤ d → (1/100:ℝ)*n < (Y:ℝ) →
    ∀ (f : F[X] → ℂ) (slope : F), (∀ P, ‖f P‖ ≤ 1) →
    (∑ t ∈ dswV F 0, ∑ Q ∈ dswM F d, ∑ w ∈ units d Q,
      ‖row ψ Y H d f slope t Q w‖^4) / (Fintype.card F:ℝ)^(4*(Y+H)+d+0) ≤
      (Fintype.card F:ℝ)^(ε*n-HighCorner.weight Y H d)

set_option maxHeartbeats 1400000 in
theorem moment_of (input : Input) (ho : Odd (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Moment ψ n ε := by
  have hex : ∃ x, ψ x ≠ 1 := by
    by_contra! hall
    apply hψ
    ext x
    exact hall x
  obtain ⟨N, hN⟩ := input F ψ (fun x y => ψ.map_add_eq_mul x y)
    (norm_addChar_eq_one ψ) hex ho (1/100) ε (by norm_num) (by norm_num) hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro Y H d hH hHY hY hd hrough f slope hf
  have ht : ∀ y ∈ ({Y} : Multiset ℕ), (1/100:ℝ)*n < (y:ℝ) := by
    intro y hy
    rw [Multiset.mem_singleton.mp hy]
    exact hrough
  have hb : ∀ x : F, ‖ψ (slope*x)‖ ≤ 1 := fun x => (norm_addChar_eq_one ψ _).le
  have h := hN n hn Y H d 0 hH hHY hY hd {Y} ht f (fun x => ψ (slope*x)) hf hb
  simp only [Nat.cast_zero, add_zero] at h
  exact h

omit [Fintype F] in
lemma phase_eq (ψ : AddChar F ℂ) {Q : F[X]} (hm : Q.Monic) (x : F[X]) :
    phase ψ Q x = residueChar F ψ Q x := by
  have hd : Q ∣ x - HMod.hMod x Q := by
    refine ⟨x / Q, ?_⟩
    linear_combination -EuclideanDomain.div_add_mod x Q
  unfold phase residueChar residueCoeff
  rw [modByMonic_eq_of_dvd_sub hm hd,
    (modByMonic_eq_self_iff hm).mpr (degree_mod_lt x hm.ne_zero)]

omit [Fintype F] in
lemma coprime_of_one {Q A x : F[X]} (h : Q ∣ A*x-1) : IsCoprime A Q := by
  obtain ⟨t, ht⟩ := h
  exact ⟨x,-t,by linear_combination ht⟩

lemma inverses_eq {d : ℕ} {Q A : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d)
    (hc : IsCoprime A Q) :
    inverses d Q A = {Polynomial.modByMonic (polyModInv Q A) Q} := by
  subst d
  let x := Polynomial.modByMonic (polyModInv Q A) Q
  have hx : x ∈ V F Q.natDegree := mem_degreeLT.mpr (by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt _ hm)
  have hinv : Q ∣ A*x-1 := by
    have h := dvd_mul_of_dvd_right (dvd_modByMonic_sub (polyModInv Q A) Q) A
    rw [mul_sub] at h
    simpa only [sub_add_sub_cancel] using dvd_add h (dvd_mul_polyModInv_sub_one hc)
  ext y
  rw [inverses, mem_filter, mem_dswV_iff, mem_singleton]
  constructor
  · rintro ⟨hy,hy'⟩
    have he := modByMonic_eq_of_dvd_sub hm (dvd_sub_polyModInv_of_mul_sub_one hc hy')
    rw [(modByMonic_eq_self_iff hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero]
      exact mem_degreeLT.mp hy)] at he
    exact he
  · rintro rfl
    exact ⟨hx,hinv⟩

lemma sum_freq (H : ℕ) (f : F[X] → ℂ) :
    (∑ t ∈ (dswV F H).erase 0, f t) = ∑ t ∈ frequencies F H, f t.val := by
  symm
  refine sum_bij (fun t _ => t.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_erase.mpr ⟨(mem_filter.mp ht).2,mem_dswV_iff.mpr t.property⟩
  · intro t ht
    obtain ⟨hne, hv⟩ := mem_erase.mp ht
    exact ⟨⟨t,mem_dswV_iff.mp hv⟩,mem_filter.mpr ⟨mem_univ _,hne⟩,rfl⟩

end
end FruitG1.Balanced
end

section
/- Specialization of the denominator and additive character in
   DswStepRoughFourthMoment, CGandGameEngineLearner/goldbach-proofs,
   Apache License 2.0. Multiplicity is included in the prime weight,
   so equal prime degrees require no separate count. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin UniqueFactorizationMonoid
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Dispersion

namespace FruitG1.Balanced
noncomputable section

variable {F : Type} [Field F] [Fintype F] {z Y H d : ℕ}

def primeWeight (z : ℕ) (h P : F[X]) : ℂ :=
  if IsCoprime P h then multiplicity z P else 0

lemma primeWeight_bound (z : ℕ) (h P : F[X]) : ‖primeWeight z h P‖ ≤ 1 := by
  unfold primeWeight
  split
  · exact norm_multiplicity _ _
  · norm_num

lemma mem_den {A : F[X]} :
    A ∈ den F Y ↔ A ∈ M F Y ∧ Irreducible A := by
  rw [den,mem_filter,mem_dswM_iff]
  constructor
  · rintro ⟨hA,_,ht⟩
    have hcard := congrArg Multiset.card ht
    rw [Multiset.card_map,Multiset.card_singleton] at hcard
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp hcard
    have hi := irreducible_of_normalized_factor P
      (show P ∈ normalizedFactors A by simp [hP])
    have hp := prod_normalizedFactors hA.1.ne_zero
    rw [hP,Multiset.prod_singleton] at hp
    exact ⟨hA,hp.irreducible hi⟩
  · rintro ⟨hA,hi⟩
    refine ⟨hA,hi.squarefree,?_⟩
    rw [normalizedFactors_irreducible hi,hA.1.normalize_eq_self,
      Multiset.map_singleton,hA.2]

lemma tails_eq (hz : z ≤ Y) (hy : Y < 3*z) (h : F[X]) :
    tails z Y h = ((univ : Finset (M F Y)).filter
      (fun U => Irreducible U.val)).filter (fun U => IsCoprime U.val h) := by
  ext U
  simp only [tails,mem_filter,mem_univ,true_and]
  constructor
  · intro hu
    exact ⟨rest_prime U.property.1 hu (U.property.2.trans_lt hy),hu.2.1⟩
  · rintro ⟨hi,hc⟩
    refine ⟨hi.squarefree,hc,?_,?_⟩
    · rw [normalizedFactors_irreducible hi,Multiset.card_singleton]
      exact odd_one
    · intro P hP
      rw [normalizedFactors_irreducible hi,U.property.1.normalize_eq_self,
        Multiset.mem_singleton] at hP
      rw [hP,U.property.2]
      exact hz

lemma opposite_mod (ψ : AddChar F ℂ) (H : ℕ) (slope : F) {Q : F[X]}
    (hm : Q.Monic) (w A : F[X]) :
    opposite ψ H slope Q (Polynomial.modByMonic w Q) A = opposite ψ H slope Q w A := by
  unfold opposite
  split
  · refine sum_congr rfl fun t _ => ?_
    congr 1
    apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
    rw [← sub_mul,← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_modByMonic_sub w Q) _) _
  · rfl

set_option maxHeartbeats 1000000 in
private lemma inner_row (ψ : AddChar F ℂ) (H Y : ℕ) (slope : F)
    {Q : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d)
    (w A : F[X]) (b : ℂ) :
    (∑ x ∈ inverses d Q A, ∑ t ∈ (dswV F H).erase 0,
      b * ψ (slope*t.coeff (H-1)) * phase ψ Q (w*t*x) * phase ψ A (X^(Y-H)*0*t)) =
      b * opposite ψ H slope Q w A := by
  by_cases hc : IsCoprime A Q
  · rw [inverses_eq hm hd hc,sum_singleton,opposite,ite_eq_left hc,mul_sum]
    rw [sum_freq]
    refine sum_congr rfl fun t _ => ?_
    have hz : phase ψ A (X^(Y-H)*0*t.val) = 1 := by
      simp [phase,ψ.map_zero_eq_one]
    have he : phase ψ Q (w*t.val*(Polynomial.modByMonic (polyModInv Q A) Q)) =
        residueChar F ψ Q (w*t.val*polyModInv Q A) := by
      rw [phase_eq ψ hm]
      apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _
    rw [hz,he,mul_one,mul_assoc]
  · have he : inverses d Q A = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => hc (coprime_of_one (mem_filter.mp hx).2)
    rw [he,sum_empty,opposite,ite_eq_right hc,mul_zero]

set_option maxHeartbeats 1200000 in
lemma row_zero (ψ : AddChar F ℂ) (H : ℕ) (h : F[X]) (slope : F)
    (hz : z ≤ Y) (hy : Y < 3*z) {Q : F[X]} (hm : Q.Monic)
    (hd : Q.natDegree = d) (w : F[X]) :
    row ψ Y H d (primeWeight z h) slope 0 Q w =
      ∑ U ∈ tails z Y h, multiplicity z U.val * opposite ψ H slope Q w U.val := by
  rw [tails_eq hz hy,sum_filter,row]
  symm
  refine sum_bij (fun U _ => U.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
  · intro U hu
    exact mem_den.mpr ⟨U.property,(mem_filter.mp hu).2⟩
  · intro A hA
    obtain ⟨hm',hi⟩ := mem_den.mp hA
    exact ⟨⟨A,hm'⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · intro U hu
    have hi := (mem_filter.mp hu).2
    rw [inner_row ψ H Y slope hm hd,normalizedFactors_irreducible hi,
      U.property.1.normalize_eq_self,Multiset.map_singleton,Multiset.prod_singleton]
    simp only [primeWeight,ite_mul,zero_mul]

end
end FruitG1.Balanced
end

section
/- Numerical margins for the reflected fourth moment. The normalized
   parameters use the degree removed by the common divisor in both the
   first coordinate and the shift. See HighCorner.normalized_fourth. -/

open scoped Classical Polynomial
open Polynomial Filter OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion HighCorner

namespace FruitG1.Balanced

variable {F : Type} [Field F] {n z Y H c g d : ℕ} {W T h : F[X]} {u v δ r : ℝ}

set_option maxHeartbeats 1200000 in
lemma geometry (s : Cell n z Y H c W T h u v (δ/100) r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hu : 2/5 ≤ u) (huv : u ≤ v) (hv : v ≤ 19/40)
    (hz : (1-u-v+δ)*n ≤ (z:ℝ)) (hlo : (2-3*u-v+δ)*n ≤ (Y:ℝ))
    (hhi : 2*(Y:ℝ)+δ*n ≤ 2*(u+v-1/2)*n)
    (hd : g+d = T.natDegree+c) (hg : (g:ℝ) ≤ (n:ℝ)/4) :
    H ≤ Y ∧ Y ≤ n ∧ (1/100:ℝ)*n < (Y:ℝ) ∧ z < d ∧
      usable (u+(g:ℝ)/n) v ((Y:ℝ)/n) δ := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr s.pos
  have huv' := mul_le_mul_of_nonneg_right huv hn.le
  have hv' := mul_le_mul_of_nonneg_right hv hn.le
  have hu' := mul_le_mul_of_nonneg_right hu hn.le
  have hδn := mul_pos hδ hn
  have hδn' := mul_le_mul_of_nonneg_right hδ' hn.le
  have hzy : (z:ℝ) ≤ Y := by exact_mod_cast s.order
  have hsum : (z:ℝ)+Y = (1-v)*n := by simpa only [Nat.cast_add] using s.two
  have hmod : (g:ℝ)+d = (1-u)*n := by
    rw [← Nat.cast_add,hd,s.one]
  have hgap : (z:ℝ)+δ*n ≤ d := by
    linarith only [hzy, hsum, hmod, huv', hv', hg, hδn', hn]
  have hg' : (0:ℝ) ≤ g := Nat.cast_nonneg _
  have hb : (Y:ℝ)/n + δ ≤ 1-v := by
    rw [← le_sub_iff_add_le,div_le_iff₀ hn]
    linarith only [hz, hsum, huv', hv', hn]
  refine ⟨?_,?_,?_,?_,?_,hb,?_,?_,fun s' w hs hw => ?_⟩
  · exact_mod_cast (show (H:ℝ) ≤ Y by
      linarith only [s.frequency,s.width,hδn,hzy,hz])
  · exact_mod_cast (show (Y:ℝ) ≤ n by
      linarith only [hsum,huv',hu',Nat.cast_nonneg (α := ℝ) z,hn])
  · linarith only [hzy,hsum,hv',hn]
  · exact_mod_cast (show (z:ℝ) < d by linarith only [hgap,hδn])
  · rw [le_div_iff₀ hn]
    linarith only [hsum,hzy]
  · rw [le_div_iff₀ hn]
    have he := div_mul_cancel₀ (g:ℝ) hn.ne'
    linarith only [he,hz,hzy,hg']
  · have he : (d:ℝ)/n = 1-(u+(g:ℝ)/n) := by
      apply mul_right_cancel₀ hn.ne'
      rw [div_mul_cancel₀ _ hn.ne', sub_mul, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith only [hmod]
    rw [← he,le_div_iff₀ hn,add_mul,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [hsum,hgap]
  · apply ceiling_margins hs hw hb
    · rw [le_div_iff₀ hn]
      have he := div_mul_cancel₀ (g:ℝ) hn.ne'
      linarith only [he,hlo,hg']
    · apply le_of_mul_le_mul_right _ hn
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
      have he := div_mul_cancel₀ (g:ℝ) hn.ne'
      linarith only [he,hhi,hg']

lemma parameters (s : Cell n z Y H c W T h u v (δ/100) r)
    (hd : g+d = T.natDegree+c) :
    (H:ℝ) = (1-(u+(g:ℝ)/n)-v+((W.natDegree:ℝ)+g)/n+0)*n ∧
    (d:ℝ) = (1-(u+(g:ℝ)/n)+0)*n ∧
    ((d+z:ℕ):ℝ) = ((1-(u+(g:ℝ)/n))+(1-v)-(Y:ℝ)/n)*n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr s.pos
  have hd' : (g:ℝ)+d = (1-u)*n := by rw [← Nat.cast_add,hd,s.one]
  have hzy : (z:ℝ)+Y = (1-v)*n := by simpa only [Nat.cast_add] using s.two
  have hg := div_mul_cancel₀ (g:ℝ) hn.ne'
  have hw := div_mul_cancel₀ ((W.natDegree:ℝ)+g) hn.ne'
  have hy := div_mul_cancel₀ (Y:ℝ) hn.ne'
  rw [Nat.cast_add]
  refine ⟨?_,?_,?_⟩ <;> linarith only [s.frequency,hd',hzy,hg,hw,hy]

lemma save_fourth {q x : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    (s : Cell n z Y H c W T h u v (δ/100) r)
    (hb : (x / q^(n+H))^4 ≤ q^((δ/2-δ)*(n:ℝ))) :
    x ≤ q^(-3*(δ/100)*(n:ℝ)) * q^(z+Y+c) := by
  have hp := zero_lt_one.trans_le hq
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr s.pos
  have hrel : (z:ℝ)+Y+W.natDegree+(T.natDegree+c:ℝ) = n+H := by exact_mod_cast s.rel
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  rw [div_pow] at hb
  refine ((div_le_iff₀ (by positivity)).mp hb).trans ?_
  rw [← Real.rpow_natCast q (n+H),← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_natCast q (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  linarith only [s.width,s.height,hrel,mul_pos hδ hn]

lemma save_large {q : ℝ} (hq : 1 ≤ q) (hδ' : δ ≤ 1/100)
    (s : Cell n z Y H c W T h u v (δ/100) r)
    (hu : 2/5 ≤ u) (huv : u ≤ v)
    (hd : g+d = T.natDegree+c) (hg : (n:ℝ)/4 < (g:ℝ)) :
    q^(d+z) * q^(Y+H) ≤ q^(-3*(δ/100)*(n:ℝ)) * q^(z+Y+c) := by
  have hp := zero_lt_one.trans_le hq
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hd' : (g:ℝ)+d = T.natDegree+(c:ℝ) := by exact_mod_cast hd
  rw [← pow_add,← Real.rpow_natCast q (d+z+(Y+H)),← Real.rpow_natCast q (z+Y+c),
    ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  linarith only [s.width,s.height,s.frequency,hd',hg,hn,
    mul_le_mul_of_nonneg_right hu hn,mul_le_mul_of_nonneg_right huv hn,
    mul_le_mul_of_nonneg_right hδ' hn]

lemma divisor_cost (F : Type) [Field F] [Fintype F] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ h : F[X], h ≠ 0 → h.natDegree ≤ n →
      ((monicDivisors h).card : ℝ) ≤ (Fintype.card F:ℝ)^(2*η*(n:ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨C,hC,hdiv⟩ := card_monicDivisors_le_rpow (F := F) hη
  filter_upwards [Reduction.eventually_linear hq hη C, eventually_ge_atTop 1]
    with n hlin hn h hh hd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : C ≤ q^(η*(n:ℝ)) := (le_mul_of_one_le_right hC.le hn').trans hlin.le
  have hb : q^(η*(h.natDegree:ℝ)) ≤ q^(η*(n:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hd) hη.le)
  refine (hdiv h hh).trans ((mul_le_mul hc hb (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (zero_lt_one.trans hq)]
  exact congrArg (fun t : ℝ => q^t) (by ring)

end FruitG1.Balanced
end

section
/- The common divisor is fixed before taking the fourth moment. This allows
   the modulus to recover the monic C and the residue to recover P.
   The fourth moment is supplied by DswStepRoughFourthMoment in
   CGandGameEngineLearner/goldbach-proofs, Apache License 2.0. -/

open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Dispersion FruitG1.Selberg

namespace FruitG1.Balanced
noncomputable section

variable {F : Type} [Field F] [Fintype F]
variable {z Y H c n : ℕ} {u v δ r : ℝ} {W T h G : F[X]}

def inner (ψ : AddChar F ℂ) (Y H : ℕ) (W T h : F[X]) (i : M F c × M F z) : ℂ :=
  ∑ U ∈ tails z Y h, multiplicity z U.val *
    column ψ H h (i.2.val * W * U.val) (T * i.1.val)

def term (ψ : AddChar F ℂ) (Y H : ℕ) (W T h : F[X]) (i : M F c × M F z) : ℂ :=
  (OddTwin.moebius F i.1.val : ℂ) * inner ψ Y H W T h i

lemma term_norm (ψ : AddChar F ℂ) (Y H : ℕ) (W T h : F[X]) (i : M F c × M F z) :
    ‖term ψ Y H W T h i‖ ≤ (Fintype.card F:ℝ)^(Y+H) := by
  rw [term,norm_mul,pow_add]
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one i.1.val)).trans
  refine sum_monic _ _ (by positivity) fun U _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_multiplicity _ _)).trans
    (column_norm ψ H _ _ _)

lemma term_zero (ψ : AddChar F ℂ) (Y H : ℕ) (h : F[X]) (i : M F c × M F z)
    (hi : ¬ IsCoprime (i.2.val * W) (T * i.1.val)) :
    term ψ Y H W T h i = 0 := by
  unfold term inner
  suffices ∀ U : M F Y, column ψ H h (i.2.val * W * U.val) (T * i.1.val) = 0 by
    simp only [this,mul_zero,sum_const_zero]
  intro U
  have hn : ¬ IsCoprime (T * i.1.val) (i.2.val * W * U.val) :=
    fun hc => hi (IsCoprime.mul_right_iff.mp hc).1.symm
  exact ite_eq_right hn

set_option maxHeartbeats 1300000 in
lemma split_amplitude (ψ : AddChar F ℂ) (z Y H c : ℕ) (W T h : F[X])
    (ht : T.Monic) (hh : h ≠ 0) :
    amplitude ψ z Y H c W T h =
      ∑ G ∈ monicDivisors h, ∑ i ∈ samples c (primes z h) W T h G, term ψ Y H W T h i := by
  have hmap : ∀ i ∈ pairs c (primes z h) W T, content (T*i.1.val) h ∈ monicDivisors h :=
    fun i _ => content_divisor ht hh _
  have he : (∑ i ∈ pairs c (primes z h) W T, term ψ Y H W T h i) =
      ∑ i ∈ (univ : Finset (M F c)) ×ˢ primes z h, term ψ Y H W T h i := by
    rw [pairs,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    next hbad => exact (term_zero ψ Y H h i hbad).symm
  unfold samples
  rw [sum_fiberwise_of_maps_to hmap,he]
  symm
  rw [sum_product,sum_comm,amplitude,broad]
  refine sum_congr rfl fun P _ => ?_
  unfold term inner wave
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => sum_congr rfl fun C _ => ?_
  rw [mul_right_comm P.val W U.val,mul_left_comm]

set_option maxHeartbeats 1500000 in
lemma reflect_inner (ψ : AddChar F ℂ) (s : Cell n z Y H c W T h u v (δ/100) r)
    (hy : Y < 3*z) {i : M F c × M F z} (hi : i ∈ samples c (primes z h) W T h G) :
    inner ψ Y H W T h i =
      row ψ Y H (T.natDegree+c-G.natDegree) (primeWeight z h) (h.coeff n-1)
        0 (modulus T G i) (residue W T h G i) := by
  obtain ⟨hg,hq,hprod,hh,_,hc,hd⟩ := sample_data s.right hi
  have hdeg := (mem_dswM_iff.mp (sample_modulus s.right hi)).2
  rw [row_zero ψ H h _ s.order hy hq hdeg,inner]
  refine sum_congr rfl fun U hu => ?_
  have hcU := (mem_filter.mp hu).2.2.1
  have huG : IsCoprime U.val G := by
    rw [← hh] at hcU
    exact (IsCoprime.mul_right_iff.mp hcU).1
  have hR := i.2.property.1.mul s.left
  have htotal : (i.2.val*W*U.val).natDegree + (G*modulus T G i).natDegree = n+H := by
    rw [hR.natDegree_mul U.property.1,i.2.property.1.natDegree_mul s.left,
      hg.natDegree_mul hq,i.2.property.2,U.property.2,hd]
    simpa only [Nat.add_right_comm z W.natDegree Y] using s.rel
  have hcol := reflect_column s.freq ψ hg hq hR U.property.1 hc huG htotal
    (h := h/G) (by rw [hh]; exact s.degree)
  rw [hh,hprod] at hcol
  rw [hcol,residue,opposite_mod ψ _ _ hq]

set_option maxHeartbeats 2200000 in
lemma layer_bound (ψ : AddChar F ℂ) (hM : Moment ψ n (δ/2))
    (s : Cell n z Y H c W T h u v (δ/100) r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hu : 2/5 ≤ u) (huv : u ≤ v) (hv : v ≤ 19/40)
    (hy : Y < 3*z) (hz : (1-u-v+δ)*n ≤ (z:ℝ)) (hlo : (2-3*u-v+δ)*n ≤ (Y:ℝ))
    (hhi : 2*(Y:ℝ)+δ*n ≤ 2*(u+v-1/2)*n) (G : F[X]) :
    ‖∑ i ∈ samples c (primes z h) W T h G, term ψ Y H W T h i‖ ≤
      (Fintype.card F:ℝ)^(-3*(δ/100)*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  let I := samples c (primes z h) W T h G
  let d := T.natDegree+c-G.natDegree
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := (Nat.one_lt_cast.mpr Fintype.one_lt_card).le
  rcases I.eq_empty_or_nonempty with hempty | ⟨i,hi⟩
  · change ‖∑ i ∈ I, term ψ Y H W T h i‖ ≤ _
    rw [hempty,sum_empty,norm_zero]
    positivity
  have hd : G.natDegree+d = T.natDegree+c := by
    have h := (sample_data s.right hi).2.2.2.2.2.2
    unfold d
    omega
  have hcard : (I.card:ℝ) ≤ q^(d+z) := sample_size s.right
  by_cases hg : (G.natDegree:ℝ) ≤ (n:ℝ)/4
  · obtain ⟨hHY,hYn,hrough,hzd,husable⟩ :=
      geometry s hδ hδ' hu huv hv hz hlo hhi hd hg
    obtain ⟨hH,hd',hs⟩ := parameters s hd
    have hsize : (I.card:ℝ) ≤
        q^(((1-(u+(G.natDegree:ℝ)/n))+(1-v)-(Y:ℝ)/n)*n) := by
      rw [← hs,Real.rpow_natCast]
      exact hcard
    let f := primeWeight z h
    let b := h.coeff n-1
    have hm := hM Y H d s.freq hHY hYn (by omega) hrough f b (primeWeight_bound z h)
    have hzero : (0:F[X]) ∈ dswV F 0 := mem_dswV_iff.mpr (Submodule.zero_mem _)
    have hnorm := HighCorner.normalized_fourth I (dswV F 0) (dswM F d) (units d)
      (row ψ Y H d f b) (modulus T G) (residue W T h G) hzero
      (fun _ hj => sample_modulus s.right hj)
      (fun _ hj => mem_filter.mpr ⟨residue_mem s.right hj,residue_unit s.right hj⟩)
      (fun _ hj _ hk => sample_inj s.right hzd hj hk)
      (fun j => (OddTwin.moebius F j.1.val : ℂ)) (fun j _ => norm_moebius_le_one _)
      (n := n) (A := Y) (H := H) (r := d) (ε := δ/2) (e := δ)
      (u := u+(G.natDegree:ℝ)/n) (v := v) (a := (Y:ℝ)/n)
      (s := ((W.natDegree:ℝ)+G.natDegree)/n) (l := 0)
      hq (div_mul_cancel₀ (Y:ℝ) (Nat.cast_ne_zero.mpr s.pos.ne')).symm
      hH hd' (by positivity) le_rfl husable hsize hm
    have he : (∑ j ∈ I, term ψ Y H W T h j) =
        ∑ j ∈ I, (OddTwin.moebius F j.1.val : ℂ) *
          row ψ Y H d f b 0 (modulus T G j) (residue W T h G j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [term,reflect_inner ψ s hy hj]
    apply save_fourth hq hδ s
    change (‖∑ j ∈ I, term ψ Y H W T h j‖ / q^(n+H))^4 ≤ _
    rw [he]
    exact hnorm
  · have htriv := sum_tame I (term ψ Y H W T h) (q^(Y+H))
      (fun j _ => term_norm ψ Y H W T h j)
    exact htriv.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (save_large hq hδ' s hu huv hd (lt_of_not_ge hg)))

theorem balanced_of (input : Input) (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (u v r : ℝ) (z Y H c : ℕ) (W T h : F[X]),
        Cell n z Y H c W T h u v η r →
        2/5 ≤ u → u ≤ v → v ≤ 19/40 → Y < 3*z →
        (1-u-v+δ)*n ≤ (z:ℝ) →
        (2-3*u-v+δ)*n ≤ (Y:ℝ) →
        2*(Y:ℝ)+δ*n ≤ 2*(u+v-1/2)*n →
        ‖amplitude ψ z Y H c W T h‖ ≤
          (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  refine ⟨δ/100,by positivity,?_⟩
  filter_upwards [moment_of input ho hψ (half_pos hδ),
    divisor_cost F (show 0 < δ/100 by positivity)] with n hm hc
  intro u v r z Y H c W T h s hu huv hv hy hz hlo hhi
  have hd := hc h s.shift s.degree
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q; positivity
  rw [split_amplitude ψ z Y H c W T h s.right s.shift]
  refine (sum_tame _ _ (q^(-3*(δ/100)*(n:ℝ))*q^(z+Y+c))
    (fun G _ => layer_bound ψ hm s hδ hδ' hu huv hv hy hz hlo hhi G)).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
  change q^(2*(δ/100)*(n:ℝ)) * (q^(-3*(δ/100)*(n:ℝ)) * q^(z+Y+c)) =
    q^(-(δ/100)*(n:ℝ)) * q^(z+Y+c)
  rw [← mul_assoc,← Real.rpow_add hq]
  congr 2
  ring

end
end FruitG1.Balanced
end
end BreachPort

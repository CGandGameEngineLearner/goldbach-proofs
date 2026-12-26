import Mathlib

namespace UnitPressureProof
open Finset Filter
noncomputable section

private def ok (e y : ℕ) : Prop := 0 < e ∧ 2 ^ e * y % 9 ∈ ({4,7} : Finset ℕ)
private instance (e y : ℕ) : Decidable (ok e y) := by unfold ok; infer_instance
private def back (e y : ℕ) : ℕ := (2^e*y-1)/3
private def Z (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, y => ∑' e : ℕ, if ok e y then t^e * Z t k (back e y) else 0

private def L (f : ℕ → ℕ → ℝ) (k : ℕ) := sInf {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = f k y}
private def U (f : ℕ → ℕ → ℝ) (k : ℕ) := sSup {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = f k y}
private def root (f : ℕ → ℝ) (k : ℕ) := f k ^ ((1 : ℝ) / (k : ℝ))

private theorem nonnegZ (t : ℝ) (ht : 0 < t) (k y : ℕ) : 0 ≤ Z t k y := by
  induction k generalizing y with
  | zero => simp [Z]
  | succ k ih =>
    rw [Z]
    apply tsum_nonneg
    intro e
    split
    · exact mul_nonneg (by positivity) (ih _)
    · exact le_rfl



private theorem unitBack (e y : ℕ) (ho : ok e y) : back e y % 3 ≠ 0 := by
  simp only [ok, mem_insert, mem_singleton] at ho
  unfold back
  omega

private theorem shortGap (y : ℕ) (hy : y % 3 ≠ 0) : ∃ e : ℕ, e ≤ 4 ∧ ok e y := by
  have g : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases g with h|h|h|h|h|h
  · exact ⟨2,by decide,by unfold ok; rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨1,by decide,by unfold ok; rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨2,by decide,by unfold ok; rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨3,by decide,by unfold ok; rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨4,by decide,by unfold ok; rw [Nat.mul_mod, h]; decide⟩
  · exact ⟨1,by decide,by unfold ok; rw [Nat.mul_mod, h]; decide⟩

-- The unrestricted geometric series is a uniform majorant at each depth.
private theorem boundedZ (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k y : ℕ) :
    Z t k y ≤ ((1-t)⁻¹)^k := by
  induction k generalizing y with
  | zero => simp [Z]
  | succ k ih =>
    rw [Z]
    have major (e : ℕ) : (if ok e y then t^e * Z t k (back e y) else 0) ≤
        t^e * ((1-t)⁻¹)^k := by
      split
      · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      · have : 0 < 1-t := by linarith
        positivity
    have geo := summable_geometric_of_lt_one ht.le ht'
    have s := geo.mul_right (((1-t)⁻¹)^k)
    have small := Summable.of_nonneg_of_le (fun e => by
      split
      · exact mul_nonneg (by positivity) (nonnegZ t ht k _)
      · exact le_rfl) major s
    have h := small.tsum_le_tsum major s
    rw [geo.tsum_mul_right, tsum_geometric_of_lt_one ht.le ht', ← pow_succ'] at h
    exact h

private theorem summ (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k y : ℕ) :
    Summable (fun e : ℕ => if ok e y then t^e * Z t k (back e y) else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_
    ((summable_geometric_of_lt_one ht.le ht').mul_right (((1-t)⁻¹)^k))
  · intro e
    split
    · exact mul_nonneg (by positivity) (nonnegZ t ht k _)
    · exact le_rfl
  · intro e
    split
    · exact mul_le_mul_of_nonneg_left (boundedZ t ht ht' k _) (by positivity)
    · have : 0 < 1-t := by linarith
      positivity

private theorem lowerZ (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k y : ℕ) (hy : y % 3 ≠ 0) :
    (t^4)^k ≤ Z t k y := by
  induction k generalizing y with
  | zero => simp [Z]
  | succ k ih =>
    obtain ⟨e,le,he⟩ := shortGap y hy
    have lb := (summ t ht ht' k y).le_tsum e (by
      intro i _
      split
      · exact mul_nonneg (by positivity) (nonnegZ t ht k _)
      · exact le_rfl)
    rw [ite_eq_left he] at lb
    rw [Z,pow_succ']
    exact (mul_le_mul (pow_le_pow_of_le_one ht.le ht'.le le)
      (ih _ (unitBack e y he)) (by positivity) (by positivity)).trans lb


private def raw (t : ℝ) (k y : ℕ) : ℝ := by
  classical
  exact (let legal : (Fin k → ℕ) → ℕ → Prop := fun b z => ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3; ∑' b : Fin k → ℕ, if legal b y then t ^ (∑ i : Fin k, b i) else (0 : ℝ))

private def legalPath {k : ℕ} (b : Fin k → ℕ) (z : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3

private def pathWeight (t : ℝ) (k y : ℕ) (b : Fin k → ℕ) : ℝ := by
  classical
  exact if legalPath b y then t ^ (∑ i : Fin k, b i) else 0

private theorem legalCons {k : ℕ} (e y : ℕ) (b : Fin k → ℕ) :
    legalPath (Fin.cons (α := fun _ => ℕ) e b) y ↔ ok e y ∧ legalPath b (back e y) := by
  constructor
  · rintro ⟨u, hu, step⟩
    have first := step 0
    simp only [Fin.cons_zero, Fin.val_zero, hu] at first
    refine ⟨⟨first.1, first.2.1⟩, fun j => u (j+1), first.2.2, ?_⟩
    intro i
    simpa only [Fin.cons_succ, Fin.val_succ] using step i.succ
  · rintro ⟨he, u, hu, step⟩
    let v : ℕ → ℕ := fun j => Nat.casesOn (motive := fun _ => ℕ) j y u
    refine ⟨v, rfl, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.val_zero]
      exact ⟨he.1, he.2, hu⟩
    | succ i =>
      simp only [Fin.cons_succ, Fin.val_succ]
      exact step i

private theorem weightCons (t : ℝ) {k : ℕ} (e y : ℕ) (b : Fin k → ℕ) :
    pathWeight t (k+1) y (Fin.cons (α := fun _ => ℕ) e b) =
      if ok e y then t^e * pathWeight t k (back e y) b else 0 := by
  classical
  unfold pathWeight
  simp only [legalCons, Fin.sum_univ_succ (Fin.cons (α := fun _ => ℕ) e b),
    Fin.cons_zero, Fin.cons_succ, pow_add]
  by_cases h : ok e y <;> simp [h, mul_ite]

-- Before interchanging the countable sums, majorize by all gap vectors
-- without the legality restriction. Each coordinate contributes a geometric sum.
private theorem allPathsSummable (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    Summable (fun b : Fin k → ℕ => t ^ (∑ i, b i)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let E := Fin.consEquiv (n := k) (fun _ => ℕ)
    apply E.summable_iff.mp
    have e : (fun b : Fin (k+1) → ℕ => t ^ (∑ i, b i)) ∘ E =
        fun p : ℕ × (Fin k → ℕ) => t ^ p.1 * t ^ (∑ i, p.2 i) := by
      funext p
      simp [Function.comp, E, Fin.sum_univ_succ, pow_add]
    rw [e]
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun a => ih.mul_left (t ^ a), ?_⟩
    · intro p
      exact mul_nonneg (pow_nonneg ht.le _) (pow_nonneg ht.le _)
    · simp only [tsum_mul_left]
      exact (summable_geometric_of_lt_one ht.le ht').mul_right _

private theorem rawEq (t : ℝ) (ht : 0 < t) (ht' : t < 1) : raw t = Z t := by
  classical
  suffices h : ∀ k y : ℕ, (∑' b, pathWeight t k y b) = Z t k y by
    funext k y
    exact h k y
  intro k
  induction k with
  | zero =>
    intro y
    let b : Fin 0 → ℕ := fun _ => 0
    have l : legalPath b y := ⟨fun _ => y, rfl, fun i => Fin.elim0 i⟩
    rw [tsum_eq_single b (fun c ne => False.elim (ne (Subsingleton.elim _ _)))]
    simp [pathWeight, l, Z]
  | succ k ih =>
    intro y
    let E := Fin.consEquiv (n := k) (fun _ => ℕ)
    have h : Summable (pathWeight t (k+1) y) := by
      refine Summable.of_nonneg_of_le ?_ ?_ (allPathsSummable t ht ht' (k+1))
      · intro b
        unfold pathWeight
        split <;> positivity
      · intro b
        unfold pathWeight
        split <;> first | exact le_rfl | positivity
    have q := E.summable_iff.mpr h
    rw [← E.tsum_eq, ← Function.comp_def (pathWeight t (k+1) y) E, q.tsum_prod, Z]
    apply tsum_congr
    intro e
    by_cases he : ok e y
    · simp only [Function.comp_apply, E, Fin.consEquiv_apply, weightCons, he, ite_true,
        tsum_mul_left, ih]
    · simp only [Function.comp_apply, E, Fin.consEquiv_apply, weightCons, he, ite_false, tsum_zero]


private theorem edges (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    0 < L (Z t) k ∧ 0 < U (Z t) k ∧
    (∀ y : ℕ, y % 3 ≠ 0 → L (Z t) k ≤ Z t k y ∧ Z t k y ≤ U (Z t) k) := by
  let s := {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = Z t k y}
  have ne : s.Nonempty := ⟨_,1,by decide,rfl⟩
  have lo : (t^4)^k ≤ sInf s := by
    apply le_csInf ne
    rintro _ ⟨y,hy,rfl⟩
    exact lowerZ t ht ht' k y hy
  have b1 : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact nonnegZ t ht k y
  have b2 : BddAbove s := by
    refine ⟨((1-t)⁻¹)^k, ?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact boundedZ t ht ht' k y
  have pos : 0 < sInf s := lt_of_lt_of_le (by positivity) lo
  exact ⟨pos, pos.trans_le (csInf_le_csSup ne b1 b2),
    fun y hy => ⟨csInf_le b1 ⟨y,hy,rfl⟩,le_csSup b2 ⟨y,hy,rfl⟩⟩⟩

-- The initial k gaps leave a unit, so either bound for the l-step tail applies.
private theorem chain (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k l y : ℕ) (hy : y % 3 ≠ 0) :
    Z t k y * L (Z t) l ≤ Z t (k+l) y ∧ Z t (k+l) y ≤ Z t k y * U (Z t) l := by
  induction k generalizing y with
  | zero =>
    rw [zero_add,Z,one_mul,one_mul]
    exact (edges t ht ht' l).2.2 y hy
  | succ k ih =>
    rw [Nat.succ_add, Z, Z]
    have S := summ t ht ht' k y
    have B := summ t ht ht' (k+l) y
    rw [← S.tsum_mul_right, ← S.tsum_mul_right]
    constructor
    · refine (S.mul_right _).tsum_le_tsum ?_ B
      intro e
      by_cases he : ok e y
      · rw [ite_eq_left he, ite_eq_left he, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih _ (unitBack e y he)).1 (by positivity)
      · simp only [he, ite_false, zero_mul, le_refl]
    · refine B.tsum_le_tsum ?_ (S.mul_right _)
      intro e
      by_cases he : ok e y
      · rw [ite_eq_left he, ite_eq_left he, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih _ (unitBack e y he)).2 (by positivity)
      · simp only [he, ite_false, zero_mul, le_refl]

private theorem mult (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k l : ℕ) :
    L (Z t) k * L (Z t) l ≤ L (Z t) (k+l) ∧ U (Z t) (k+l) ≤ U (Z t) k * U (Z t) l := by
  have ne : {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = Z t (k+l) y}.Nonempty :=
    ⟨_,1,by decide,rfl⟩
  have u := edges t ht ht' k
  have v := edges t ht ht' l
  constructor
  · apply le_csInf ne
    rintro _ ⟨y,hy,rfl⟩
    exact (mul_le_mul_of_nonneg_right (u.2.2 y hy).1 v.1.le).trans (chain t ht ht' k l y hy).1
  · apply csSup_le ne
    rintro _ ⟨y,hy,rfl⟩
    exact (chain t ht ht' k l y hy).2.trans (mul_le_mul_of_nonneg_right (u.2.2 y hy).2 v.2.1.le)


private theorem backDigit (k e y : ℕ) (hy : ok e y) :
    2^e*y % 3^(k+2) = 3 * (back e y % 3^(k+1)) + 1 := by
  have ho := hy.2
  simp only [mem_insert, mem_singleton] at ho
  have h9 : 9 ∣ 3^(k+2) := Nat.pow_dvd_pow 3 (by omega : 2 ≤ k+2)
  have h := Nat.mod_mod_of_dvd (2^e*y) h9
  have hd : 2^e*y % 3^(k+2) / 3 = back e y % 3^(k+1) := by
    unfold back
    rw [show (2^e*y-1)/3 = 2^e*y/3 by omega, pow_succ' 3 (k+1),
      Nat.mod_mul_right_div_self]
  omega

-- Each backward step removes one ternary digit of dependence on the endpoint.
private theorem modZ (t : ℝ) (k y z : ℕ) (h : y ≡ z [MOD 3^(k+1)]) :
    Z t k y = Z t k z := by
  induction k generalizing y z with
  | zero => rfl
  | succ k ih =>
    rw [Z, Z]
    apply tsum_congr
    intro e
    have he := h.mul_left (2^e)
    have h9 : 9 ∣ 3^(k+2) := Nat.pow_dvd_pow 3 (by omega : 2 ≤ k+2)
    have same : ok e y ↔ ok e z := by
      unfold ok
      rw [show 2^e*y % 9 = 2^e*z % 9 from he.of_dvd h9]
    by_cases hy : ok e y
    · have hz := same.mp hy
      rw [ite_eq_left hy, ite_eq_left hz]
      change 2^e*y % 3^(k+2) = 2^e*z % 3^(k+2) at he
      rw [backDigit k e y hy, backDigit k e z hz] at he
      rw [ih _ _ (show back e y ≡ back e z [MOD 3^(k+1)] by unfold Nat.ModEq; omega)]
    · rw [ite_eq_right hy, ite_eq_right (mt same.mpr hy)]

private def unitsAt (k : ℕ) := (range (3^(k+1))).filter (fun y => y % 3 ≠ 0)

-- On one full period multiplication by 2^e permutes the residue classes.
-- Among the classes surviving the step, each admissible next state occurs once.
private theorem backSum (t : ℝ) (k e : ℕ) (he : 0 < e) :
    (∑ y ∈ unitsAt (k+1), if ok e y then t^e * Z t k (back e y) else 0) =
    t^e * ∑ z ∈ unitsAt k, Z t k z := by
  let m := 3^(k+2)
  let f := fun y : ℕ => 2^e*y % m
  have mf : Set.MapsTo f ↑(range m) ↑(range m) := by
    intro i _
    exact mem_range.mpr (Nat.mod_lt _ (by unfold m; positivity))
  have inj : Set.InjOn f ↑(range m) := by
    intro i hi j hj hij
    have co : Nat.Coprime m (2^e) :=
      ((show Nat.Coprime 3 2 by decide).pow_left (k+2)).pow_right e
    have h : i ≡ j [MOD m] := Nat.ModEq.cancel_left_of_coprime co hij
    exact h.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have surj := surjOn_of_injOn_of_card_le f mf inj le_rfl
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun y _ => back e y % 3^(k+1)) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨_, ho⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (show 3 ∣ 3^(k+1) from dvd_pow_self _ (by omega))]
    exact unitBack e y ho
  · intro y hy z hz eq
    obtain ⟨hm, hoy⟩ := mem_filter.mp hy
    obtain ⟨hn, hoz⟩ := mem_filter.mp hz
    apply inj (mem_filter.mp hm).1 (mem_filter.mp hn).1
    change 2^e*y % 3^(k+2) = 2^e*z % 3^(k+2)
    rw [backDigit k e y hoy, backDigit k e z hoz, eq]
  · intro z hz
    obtain ⟨hm,hu⟩ := mem_filter.mp hz
    have hzlt := mem_range.mp hm
    have lt : 3*z+1 < m := by unfold m; rw [pow_succ' 3 (k+1)]; omega
    obtain ⟨y, hy, eq⟩ := surj (show 3*z+1 ∈ range m from mem_range.mpr lt)
    change 2^e*y % 3^(k+2) = 3*z+1 at eq
    have h9 : 9 ∣ 3^(k+2) := Nat.pow_dvd_pow 3 (by omega : 2 ≤ k+2)
    have red := Nat.mod_mod_of_dvd (2^e*y) h9
    rw [eq] at red
    have hyu : y % 3 ≠ 0 := by
      intro h
      have u : 2^e*y % 3 = 0 := by rw [Nat.mul_mod, h, Nat.mul_zero]
      omega
    have ho : ok e y := by
      refine ⟨he, ?_⟩
      simp only [mem_insert, mem_singleton]
      omega
    refine ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, hyu⟩, ho⟩, ?_⟩
    rw [backDigit k e y ho] at eq
    omega
  · intro y _
    exact congrArg (t^e * ·) (modZ _ _ _ _ (Nat.mod_mod _ _).symm)

private theorem mean (t : ℝ) (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    (∑ y ∈ (range (3^(k+1))).filter (fun y => y % 3 ≠ 0), Z t k y) =
      (2:ℝ) * (t/(1-t))^k := by
  change (∑ y ∈ unitsAt k, Z t k y) = _
  induction k with
  | zero =>
    have u : unitsAt 0 = {1,2} := by decide
    rw [u]
    norm_num [Z]
  | succ k ih =>
    let f (y e : ℕ) := if ok e y then t^e * Z t k (back e y) else 0
    have hs (y) (_ : y ∈ unitsAt (k+1)) : Summable (f y) := summ t ht ht' k y
    have hz : (∑ y ∈ unitsAt (k+1), f y 0) = 0 := by
      exact sum_eq_zero fun y _ => ite_eq_right (fun h => Nat.lt_irrefl 0 h.1)
    have he (i : ℕ) : (∑ y ∈ unitsAt (k+1), f y (i+1)) =
        t^i * (t * (2 * (t/(1-t))^k)) := by
      rw [← ih, ← mul_assoc, ← pow_succ]
      exact backSum t k _ (by omega)
    change (∑ y ∈ unitsAt (k+1), ∑' e, f y e) = _
    rw [← Summable.tsum_finsetSum hs, (summable_sum hs).tsum_eq_zero_add, hz,
      zero_add, tsum_congr he, tsum_mul_right, tsum_geometric_of_lt_one ht.le ht', pow_succ]
    simp only [div_eq_mul_inv]
    ring


private theorem unitsCount (m : ℕ) :
    ((range (3*m)).filter (fun y => y % 3 ≠ 0)).card = 2*m := by
  rw [card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    split_ifs <;> omega

-- The residue class average lies between the two extremal values at each depth.
private theorem average (t : ℝ) (_ht : 0 < t) (_ht' : t < 1) (k : ℕ)
    (hb : ∀ y : ℕ, y % 3 ≠ 0 → L (Z t) k ≤ Z t k y ∧ Z t k y ≤ U (Z t) k)
    (hmean : (∑ y ∈ (range (3^(k+1))).filter (fun y => y % 3 ≠ 0), Z t k y) =
      (2:ℝ) * (t/(1-t))^k) :
    L (Z t) k ≤ (t/(3*(1-t)))^k ∧ (t/(3*(1-t)))^k ≤ U (Z t) k := by
  let S := (range (3^(k+1))).filter (fun y => y % 3 ≠ 0)
  have count : S.card = 2 * 3^k := by
    unfold S
    rw [pow_succ', unitsCount]
  have pos : 0 < (S.card : ℝ) := by rw [count]; positivity
  have mass : (∑ y ∈ S, Z t k y) = (S.card : ℝ) * (t/(3*(1-t)))^k := by
    have e : (3 : ℝ) * (t / (3 * (1-t))) = t / (1-t) := by
      have hp := sub_pos.mpr _ht'
      field_simp
    rw [hmean, count, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      mul_assoc, ← mul_pow, e]
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [← mass, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y hy => (hb y (mem_filter.mp hy).2).1)
  · apply le_of_mul_le_mul_left _ pos
    rw [← mass, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y hy => (hb y (mem_filter.mp hy).2).2)


-- Fekete's lemma applied above a fixed geometric lower bound.
private theorem lowerLimit (f : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (hf : ∀ k, 0 < f k) (hbound : ∀ k, d^k ≤ f k) (hm : Submultiplicative f) :
    ∃ v : ℝ, d ≤ v ∧ (∀ k : ℕ, 0 < k → v ≤ root f k) ∧
      Tendsto (root f) atTop (nhds v) := by
  have nn (k : ℕ) := (hf k).le
  have ht : Tendsto (root f) atTop (nhds hm.lim) := by
    unfold root
    simpa only [one_div] using hm.tendsto_lim nn
  refine ⟨hm.lim, ge_of_tendsto ht ?_, ?_, ht⟩
  · apply (eventually_gt_atTop (0 : ℕ)).mono
    intro k hk
    unfold root
    rw [one_div]
    exact (Real.pow_rpow_inv_natCast hd.le hk.ne').symm.le.trans
      (Real.rpow_le_rpow (by positivity) (hbound k) (by positivity))
  · intro k hk
    simpa only [root, one_div] using hm.lim_le_rpow nn hk.ne'

private theorem limits (a b : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (ha' : ∀ k, a k ≤ c^k)
    (hb' : ∀ k, c^k ≤ b k) (hm : ∀ k l, a k * a l ≤ a (k+l))
    (hn : ∀ k l, b (k+l) ≤ b k * b l) :
    ∃ u v : ℝ, 0 < u ∧ u ≤ c ∧ c ≤ v ∧
      IsLUB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = root a k} u ∧
      IsGLB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = root b k} v ∧
      Filter.Tendsto (root a) Filter.atTop (nhds u) ∧
      Filter.Tendsto (root b) Filter.atTop (nhds v) := by
  let f := fun k => (a k)⁻¹
  have su : Submultiplicative f := by
    intro k l
    unfold f
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (ha k) (ha l)) (hm k l)
  have bd (k : ℕ) : (c⁻¹)^k ≤ f k := by
    rw [inv_pow]
    exact inv_anti₀ (ha k) (ha' k)
  obtain ⟨w,cw,wa,tw⟩ :=
    lowerLimit f c⁻¹ (inv_pos.mpr hc) (fun k => inv_pos.mpr (ha k)) bd su
  obtain ⟨v,cv,vb,tv⟩ := lowerLimit b c hc hb hb' hn
  have wp := lt_of_lt_of_le (inv_pos.mpr hc) cw
  have pair (k : ℕ) : (root f k)⁻¹ = root a k := by
    unfold root f
    rw [Real.inv_rpow (ha k).le, inv_inv]
  have ta : Tendsto (root a) atTop (nhds w⁻¹) :=
    (tw.inv₀ wp.ne').congr' (Eventually.of_forall pair)
  refine ⟨w⁻¹,v,inv_pos.mpr wp,?_,cv,⟨?_,?_⟩,⟨?_,?_⟩,ta,tv⟩
  · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc) cw
  · rintro _ ⟨k,hk,rfl⟩
    rw [← pair k]
    exact inv_anti₀ wp (wa k hk)
  · intro y hy
    exact le_of_tendsto ta ((eventually_gt_atTop (0 : ℕ)).mono
      fun k hk => hy ⟨k,hk,rfl⟩)
  · rintro _ ⟨k,hk,rfl⟩
    exact vb k hk
  · intro y hy
    exact ge_of_tendsto tv ((eventually_gt_atTop (0 : ℕ)).mono
      fun k hk => hy ⟨k,hk,rfl⟩)

end
end UnitPressureProof

open UnitPressureProof in
theorem Conjectures.Collatz.InverseUnitPressure : (by
  classical
  exact (∀ t : ℝ, 0 < t → t < 1 → let Z : ℕ → ℕ → ℝ := fun k y => let legal : (Fin k → ℕ) → ℕ → Prop := fun b z => ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3; ∑' b : Fin k → ℕ, if legal b y then t ^ (∑ i : Fin k, b i) else (0 : ℝ); let a : ℕ → ℝ := fun k => sInf {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = Z k y}; let b : ℕ → ℝ := fun k => sSup {x : ℝ | ∃ y : ℕ, y % 3 ≠ 0 ∧ x = Z k y}; let root : (ℕ → ℝ) → ℕ → ℝ := fun f k => f k ^ ((1 : ℝ) / (k : ℝ)); ∃ u v : ℝ, 0 < u ∧ u ≤ t / (3 * (1-t)) ∧ t / (3 * (1-t)) ≤ v ∧ IsLUB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = root a k} u ∧ IsGLB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = root b k} v ∧ Filter.Tendsto (root a) Filter.atTop (nhds u) ∧ Filter.Tendsto (root b) Filter.atTop (nhds v))) := by
  intro t ht ht' Z' a b f
  have sides := edges t ht ht'
  have ave (k : ℕ) := average t ht ht' k (sides k).2.2 (mean t ht ht' k)
  have pos : 0 < 1 - t := sub_pos.mpr ht'
  have result := limits (L (Z t)) (U (Z t)) (t / (3 * (1-t))) (by positivity)
    (fun k => (sides k).1) (fun k => (sides k).2.1)
    (fun k => (ave k).1) (fun k => (ave k).2)
    (fun k l => (mult t ht ht' k l).1) (fun k l => (mult t ht ht' k l).2)
  rw [← rawEq t ht ht'] at result
  exact result

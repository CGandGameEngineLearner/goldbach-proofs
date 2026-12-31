import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section
open Finset
namespace PairThird

variable {R K I V : Type*} [CommRing R] [CommRing K] [Fintype I] [Fintype V]

def read (f : R →+* K) (g : I → K) (x : I → R) : K :=
  ∑ i, f (x i) * g i

def quad (f : R →+* K) (g : I → K) (B : I → I → R) : K :=
  ∑ i, ∑ j, f (B i j) * g i * g j

def gram (e : V → R) (m : V → I → R) (i j : I) : R :=
  ∑ v, e v * m v i * m v j

def split (f : R →+* K) (g : I → K) (inside : I → Prop) : Prop :=
  ∀ B : I → I → R, (∀ i j, B i j = B j i) →
    (∀ i, ∑ j, B i j = 0) → (∀ i, inside i → B i i = 0) →
    quad f g B = 0 → ∀ i, inside i → ∀ j, B i j = 0

def shifted (e : V → R) (m : V → I → R) (a : I → R) (v : V) (i : I) : R :=
  m v i + e v * a i

omit [Fintype V] in
theorem read_shift (f : R →+* K) (g : I → K) (e : V → R) (m : V → I → R)
    (a : I → R) (v : V) :
    read f g (shifted e m a v) = read f g (m v) + f (e v) * read f g a := by
  simp only [read, shifted, map_add, map_mul, add_mul, sum_add_distrib, mul_assoc, mul_sum]

theorem read_sum (f : R →+* K) (g : I → K) (e : V → R) (m : V → I → R) :
    read f g (fun i => ∑ v, e v * m v i) = ∑ v, f (e v) * read f g (m v) := by
  simp only [read, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem read_gram (f : R →+* K) (g : I → K) (e : V → R) (m : V → I → R) :
    quad f g (gram e m) = ∑ v, f (e v) * read f g (m v)^2 := by
  let t := fun i j v => f (e v) * f (m v i) * f (m v j) * g i * g j
  calc
    _ = ∑ i, ∑ j, ∑ v, t i j v := by
      simp only [quad, gram, map_sum, map_mul, sum_mul, t]
    _ = ∑ i, ∑ v, ∑ j, t i j v := by
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ v, ∑ i, ∑ j, t i j v := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro v _
      rw [pow_two]
      unfold read
      rw [sum_mul, mul_sum]
      refine sum_congr rfl ?_
      intro i _
      rw [mul_sum, mul_sum]
      refine sum_congr rfl ?_
      intro j _
      unfold t
      ring

theorem squares (s m : V → K) (a : K) :
    (∑ v, (m v + s v*a)^2) - (∑ v, (m v - s v*a)^2) =
    4*a*(∑ v, s v*m v) := by
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem cubes (s m : V → K) (a : K)
    (sgn : ∀ v, s v ^ 2 = 1) (bal : ∑ v, s v = 0) :
    (∑ v, (m v + s v*a)^3) - (∑ v, (m v - s v*a)^3) =
    6*a*(∑ v, s v*m v^2) := by
  calc
    _ = 6*a*(∑ v, s v*m v^2) + 2*a^3*(∑ v, s v) := by
      rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro v _
      calc
        _ = 6*a*(s v*m v^2) + 2*a^3*(s v*(s v^2)) := by ring
        _ = _ := by rw [sgn v, mul_one]
    _ = _ := by rw [bal, mul_zero, add_zero]

theorem recover [IsDomain K] [CharZero K]
    (f : R →+* K) (g : I → K) (inside : I → Prop)
    (faith : ∀ x, read f g x = 0 → x = 0) (sep : split f g inside)
    (e : V → R) (m : V → I → R) (a : I → R) (d : R)
    (sgn : ∀ v, e v ^ 2 = 1) (bal : ∑ v, e v = 0)
    (degree : ∀ v, ∑ i, m v i = d)
    (binary : ∀ i, inside i → ∀ v, m v i ^ 2 = m v i)
    (present : ∃ i, inside i ∧ ∃ j, gram e m i j ≠ 0)
    (two : (∑ v, read f g (shifted e m a v)^2) =
          ∑ v, read f g (shifted e m (-a) v)^2)
    (three : (∑ v, read f g (shifted e m a v)^3) =
          ∑ v, read f g (shifted e m (-a) v)^3) :
    a = 0 := by
  by_contra bad
  have nz : read f g a ≠ 0 := fun h => bad (faith a h)
  have neg : read f g (-a) = -read f g a := by
    simp only [read, Pi.neg_apply, map_neg, neg_mul, sum_neg_distrib]
  simp only [read_shift, neg, mul_neg, ← sub_eq_add_neg] at two three
  have c1 := squares (fun v => f (e v)) (fun v => read f g (m v)) (read f g a)
  rw [two, sub_self] at c1
  have nonfour : (4 : K) * read f g a ≠ 0 := mul_ne_zero (by norm_num) nz
  have lin : (fun i => ∑ v, e v * m v i) = 0 := by
    apply faith
    rw [read_sum]
    exact (mul_eq_zero.mp c1.symm).resolve_left nonfour
  have coord (i : I) : ∑ v, e v * m v i = 0 := congrFun lin i
  have c2 := cubes (fun v => f (e v)) (fun v => read f g (m v)) (read f g a)
    (fun v => by rw [← map_pow, sgn v, map_one])
    (by rw [← map_sum, bal, map_zero])
  rw [three, sub_self] at c2
  have nonsix : (6 : K) * read f g a ≠ 0 := mul_ne_zero (by norm_num) nz
  have quadZero : quad f g (gram e m) = 0 := by
    rw [read_gram]
    exact (mul_eq_zero.mp c2.symm).resolve_left nonsix
  have symm (i j : I) : gram e m i j = gram e m j i :=
    sum_congr rfl fun _ _ => by ring
  have rows (i : I) : ∑ j, gram e m i j = 0 := by
    unfold gram
    rw [sum_comm]
    simp only [← mul_sum, degree, ← sum_mul, coord, zero_mul]
  have diag (i : I) (hi : inside i) : gram e m i i = 0 := by
    unfold gram
    simp only [mul_assoc, ← pow_two, binary i hi, coord]
  obtain ⟨i, hi, j, witness⟩ := present
  exact witness (sep _ symm rows diag quadZero i hi j)

end PairThird
end

section
open Finset PowerSeries
namespace PairOrders

variable {R I : Type*} [CommRing R]

noncomputable def unitTail (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun k => if n ∣ k then 1 else 0)

noncomputable def wave (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  X^n * unitTail R n

theorem unit_zero (n : ℕ) : constantCoeff (unitTail R n) = 1 := by
  simp [unitTail]

theorem resolvent {n : ℕ} (hn : 0 < n) :
    (1-X^n)*wave R n = X^n := by
  have aux : (1-X^n)*unitTail R n = 1 := by
    rw [sub_mul, one_mul]
    ext k
    rw [map_sub]
    by_cases h : k < n
    · have z : X^n ∣ X^n * unitTail R n := dvd_mul_right _ _
      rw [X_pow_dvd_iff.mp z k h, sub_zero]
      by_cases hk : k = 0
      · simp [hk, unitTail]
      · have nd : ¬n ∣ k := fun H => (Nat.not_le.mpr h) (Nat.le_of_dvd (by omega) H)
        simp [unitTail, nd, coeff_one, hk]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [Nat.add_comm n d, coeff_X_pow_mul]
      have nz : d+n ≠ 0 := by omega
      have dv : n ∣ d+n ↔ n ∣ d := (Nat.dvd_add_iff_left (dvd_refl n)).symm
      simp only [unitTail, coeff_mk, dv, sub_self, coeff_one, nz, ↓reduceIte]
  unfold wave
  rw [mul_left_comm, aux, mul_one]

theorem piece {a : R} {m n : ℕ} (F : PowerSeries R)
    (base : constantCoeff F = 1) (h : m ≤ n) :
    coeff m (C a * (X^n * F)) = if n = m then a else 0 := by
  rw [coeff_C_mul]
  by_cases eq : n = m
  · subst m
    have s := coeff_X_pow_mul F n 0
    rw [zero_add, coeff_zero_eq_constantCoeff_apply, base] at s
    rw [s, mul_one, ite_eq_left rfl]
  · rw [ite_eq_right eq, X_pow_dvd_iff.mp (dvd_mul_right (X^n) F) m (by omega), mul_zero]

variable [Fintype I]

theorem linear (l : I → ℕ) (inj : Function.Injective l) (x : I → R)
    (eq : PairThird.read C (fun i => wave R (l i)) x = 0) : x = 0 := by
  classical
  by_contra bad
  let S := univ.filter (fun i => x i ≠ 0)
  have non : S.Nonempty := by
    by_contra no
    exact bad (funext fun i => by
      by_contra h
      exact no ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  obtain ⟨a, ha, least⟩ := exists_min_image S l non
  have one (i : I) : coeff (l a) (C (x i) * wave R (l i)) =
      if i = a then x i else 0 := by
    by_cases hi : x i = 0
    · simp [hi]
    · have h := least i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      rw [wave, piece _ (unit_zero _) h]
      simp only [inj.eq_iff]
  have taken := congrArg (coeff (l a)) eq
  simp only [PairThird.read, map_sum, one, sum_ite_eq', mem_univ, ↓reduceIte, map_zero] at taken
  exact (mem_filter.mp ha).2 taken

def Sidon (l : I → ℕ) :=
  ∀ i j a b, l i + l j = l a + l b → (i = a ∧ j = b) ∨ (i = b ∧ j = a)

omit [Fintype I] in
theorem injective {l : I → ℕ} (sid : Sidon l) : Function.Injective l := by
  intro i j h
  exact (sid i i j j (by rw [h])).elim And.left And.left

theorem quadratic [IsDomain R] [NeZero (2 : R)]
    (l : I → ℕ) (sid : Sidon l) (B : I → I → R)
    (sym : ∀ i j, B i j = B j i)
    (eq : PairThird.quad C (fun i => wave R (l i)) B = 0) :
    ∀ i j, B i j = 0 := by
  classical
  intro u v
  by_contra bad
  let S := univ.filter (fun p : I × I => B p.1 p.2 ≠ 0)
  have non : S.Nonempty := ⟨(u,v), mem_filter.mpr ⟨mem_univ _, bad⟩⟩
  obtain ⟨⟨a,b⟩, hab, least⟩ := exists_min_image S (fun p => l p.1 + l p.2) non
  have nz : B a b ≠ 0 := (mem_filter.mp hab).2
  let t := fun i j => coeff (l a+l b) (C (B i j) * wave R (l i) * wave R (l j))
  have one (i j : I) : t i j = if l i+l j = l a+l b then B i j else 0 := by
    by_cases h : B i j = 0
    · simp [t, h]
    · have le : l a+l b ≤ l i+l j :=
        least (i,j) (mem_filter.mpr ⟨mem_univ _, h⟩)
      have z : constantCoeff (unitTail R (l i) * unitTail R (l j)) = 1 := by
        rw [map_mul, unit_zero, unit_zero, one_mul]
      have e : wave R (l i) * wave R (l j) =
          X^(l i+l j) * (unitTail R (l i)*unitTail R (l j)) := by
        rw [wave, wave, pow_add, mul_mul_mul_comm]
      unfold t
      rw [mul_assoc, e, piece _ z le]
  have taken : ∑ i, ∑ j, t i j = 0 := by
    have p := congrArg (coeff (l a+l b)) eq
    simpa only [PairThird.quad, map_sum, map_zero, t] using p
  by_cases ab : a = b
  · subst b
    have mark (i j : I) : t i j = if i = a then (if j = a then B a a else 0) else 0 := by
      rw [one]
      by_cases h : l i+l j = l a+l a
      · obtain ⟨rfl, rfl⟩ := (or_self_iff.mp (sid i j a a h))
        simp
      · by_cases k : i = a
        · subst i
          have ne : j ≠ a := by intro m; exact h (by rw [m])
          rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right ne]
        · simp [h, k]
    simp [mark, sum_ite_irrel] at taken
    exact nz taken
  · have mark (i j : I) : t i j =
        (if i = a then (if j = b then B a b else 0) else 0) +
        (if i = b then (if j = a then B a b else 0) else 0) := by
      rw [one]
      by_cases h : l i+l j = l a+l b
      · rcases sid i j a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [ab]
        · simp [ab, h, sym]
      · rw [ite_eq_right h]
        have h1 : ¬(i = a ∧ j = b) := by
          rintro ⟨rfl, rfl⟩
          exact h rfl
        have h2 : ¬(i = b ∧ j = a) := by
          rintro ⟨rfl, rfl⟩
          exact h (Nat.add_comm _ _)
        split_ifs <;> simp_all only [not_true_eq_false, and_self, zero_add]
    simp only [mark, sum_add_distrib, sum_ite_irrel, sum_ite_eq', mem_univ,
      ↓reduceIte, sum_const_zero] at taken
    exact nz ((mul_eq_zero.mp (show 2 * B a b = 0 from (two_mul _).trans taken)).resolve_left
      two_ne_zero)

theorem split [IsDomain R] [NeZero (2 : R)] (l : I → ℕ)
    (sid : Sidon l) (inside : I → Prop) :
    PairThird.split (PowerSeries.C (R := R)) (fun i => wave R (l i)) inside := by
  intro B sym _ _ eq i _ j
  exact quadratic l sid B sym eq i j

theorem recover {V : Type*} [Fintype V] [IsDomain R] [CharZero R]
    (l : I → ℕ) (sid : Sidon l) (inside : I → Prop)
    (e : V → R) (m : V → I → R) (a : I → R) (d : R)
    (sgn : ∀ v, e v ^ 2 = 1) (bal : ∑ v, e v = 0)
    (degree : ∀ v, ∑ i, m v i = d)
    (binary : ∀ i, inside i → ∀ v, m v i ^ 2 = m v i)
    (present : ∃ i, inside i ∧ ∃ j, PairThird.gram e m i j ≠ 0)
    (two : (∑ v, PairThird.read C (fun i => wave R (l i)) (PairThird.shifted e m a v)^2) =
      ∑ v, PairThird.read C (fun i => wave R (l i)) (PairThird.shifted e m (-a) v)^2)
    (three : (∑ v, PairThird.read C (fun i => wave R (l i)) (PairThird.shifted e m a v)^3) =
      ∑ v, PairThird.read C (fun i => wave R (l i)) (PairThird.shifted e m (-a) v)^3) :
    a = 0 := by
  let : CharZero (PowerSeries R) := by
    refine ⟨?_⟩
    intro i j eq
    have h := congrArg constantCoeff eq
    simp only [map_natCast, Nat.cast_inj] at h
    exact h
  exact PairThird.recover (R := R) (K := PowerSeries R) (I := I) (V := V)
    C (fun i => wave R (l i)) inside (linear l (injective sid)) (split l sid inside)
    e m a d sgn bal degree binary present two three

end PairOrders
end

theorem Conjectures.ArxivProblems.SidonShiftMomentCriterion :
  (by
  classical
  exact ∀ (R I V : Type) [CommRing R] [IsDomain R] [CharZero R] [Fintype I] [Fintype V]
    (l : I → ℕ) (m : V → I → R) (e : V → R) (a : I → R),
    (∀ i j u v, l i + l j = l u + l v → (i = u ∧ j = v) ∨ (i = v ∧ j = u)) →
    (∀ v, e v ^ 2 = 1) → (∑ v, e v) = 0 →
    let g := fun i => (PowerSeries.X : PowerSeries R)^(l i) *
      PowerSeries.mk (fun t => if l i ∣ t then (1:R) else 0)
    let M := fun (x : I → R) (k : ℕ) =>
      ∑ v, (∑ i, PowerSeries.C (m v i + e v * x i) * g i)^k
    (M a 2 = M (-a) 2 ∧ M a 3 = M (-a) 3) ↔
    a = 0 ∨ ((∀ i, ∑ v, e v * m v i = 0) ∧
      ∀ i j, ∑ v, e v * m v i * m v j = 0)) := by
  intro R I V _ _ _ _ _ l m e a sid sgn bal g M
  let f : R →+* PowerSeries R := PowerSeries.C
  let L := PairThird.read f g
  let B := PairThird.gram e m
  let b := fun i => ∑ v, e v * m v i
  letI : CharZero (PowerSeries R) := by
    refine ⟨?_⟩
    intro i j eq
    have h := congrArg PowerSeries.constantCoeff eq
    simp only [map_natCast, Nat.cast_inj] at h
    exact h
  have neg : L (-a) = -L a := by
    simp only [L, PairThird.read, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
  have formula (k : ℕ) : M a k - M (-a) k =
      (∑ v, (L (m v) + f (e v) * L a)^k) - ∑ v, (L (m v) - f (e v) * L a)^k := by
    change (∑ v, L (PairThird.shifted e m a v)^k) -
        (∑ v, L (PairThird.shifted e m (-a) v)^k) = _
    unfold L at neg ⊢
    simp only [PairThird.read_shift, neg, mul_neg, ← sub_eq_add_neg]
  have two : M a 2 - M (-a) 2 = 4 * L a * L b := by
    rw [formula, PairThird.squares]
    exact congrArg (fun z => 4 * L a * z) (PairThird.read_sum f g e m).symm
  have three : M a 3 - M (-a) 3 = 6 * L a * PairThird.quad f g B := by
    rw [formula, PairThird.cubes _ _ _ (fun v => by rw [← map_pow, sgn v, map_one])
      (by rw [← map_sum, bal, map_zero])]
    exact congrArg (fun z => 6 * L a * z) (PairThird.read_gram f g e m).symm
  by_cases h : a = 0
  · simp [h]
  have nz : L a ≠ 0 := fun z => h (PairOrders.linear l (PairOrders.injective sid) a z)
  rw [← sub_eq_zero, ← sub_eq_zero (a := M a 3), two, three]
  constructor
  · rintro ⟨t,u⟩
    right
    have lin := PairOrders.linear l (PairOrders.injective sid) b
      ((mul_eq_zero.mp t).resolve_left (mul_ne_zero (by norm_num) nz))
    have symm : ∀ i j, B i j = B j i := by
      intro i j
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact ⟨fun i => congrFun lin i, PairOrders.quadratic l sid B symm
      ((mul_eq_zero.mp u).resolve_left (mul_ne_zero (by norm_num) nz))⟩
  · rintro (z | ⟨v,w⟩)
    · exact (h z).elim
    have hb : b = 0 := funext v
    have hB : B = 0 := funext (fun i => funext (w i))
    simp [hb,hB,L,PairThird.read,PairThird.quad]

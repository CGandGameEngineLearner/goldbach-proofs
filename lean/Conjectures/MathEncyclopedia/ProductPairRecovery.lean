import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.GCD
import Mathlib.Order.Lattice.Nat

section
open Finset
namespace PairMatrix

abbrev Table := ℕ → ℕ → ℤ

def away (n : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ := ∏ k ∈ (range n).erase i, a k

def others (n : ℕ) (a : ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∏ k ∈ ((range n).erase i).erase j, a k

def encode (n : ℕ) (a b : ℕ → ℤ) (t : Table) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    if j < i then t i j * b i * b j * others n a i j else 0

def row (n : ℕ) (b u : ℕ → ℤ) (t : Table) (i : ℕ) : ℤ :=
  ∑ j ∈ range n, ((if i < j then t j i * b j * u (j-i) else 0) -
    (if j < i then t i j * b j * u (i-j) else 0))

private theorem partial_fraction {n : ℕ} {S D : ℤ} {a u : ℕ → ℤ}
    (ha : ∀ i, a i = 1 + S * (i+1 : ℤ))
    (hu : ∀ d : ℕ, 0 < d → d < n → (d : ℤ) * u d = D)
    {i j : ℕ} (hi : i < n) (hj : j < i) :
    (away n a j - away n a i) * u (i-j) = S * D * others n a i j := by
  have ei : away n a i = a j * others n a i j :=
    (mul_prod_erase _ a (mem_erase.mpr ⟨hj.ne, mem_range.mpr (hj.trans hi)⟩)).symm
  have ej : away n a j = a i * others n a i j := by
    rw [others, erase_right_comm]
    exact (mul_prod_erase _ a (mem_erase.mpr ⟨hj.ne', mem_range.mpr hi⟩)).symm
  have diff : a i - a j = S * ((i-j : ℕ) : ℤ) := by
    rw [ha, ha, Nat.cast_sub hj.le]
    ring
  rw [ei, ej, ← sub_mul, diff, ← hu (i-j) (by omega) (by omega)]
  ring

theorem expansion {n : ℕ} {S D : ℤ} {a u : ℕ → ℤ} (b : ℕ → ℤ) (t : Table)
    (ha : ∀ i, a i = 1 + S * (i+1 : ℤ))
    (hu : ∀ d : ℕ, 0 < d → d < n → (d : ℤ) * u d = D) :
    S * D * encode n a b t = ∑ i ∈ range n, b i * away n a i * row n b u t i := by
  let term (i j : ℕ) : ℤ :=
    if i < j then b i * away n a i * (t j i * b j * u (j-i)) else 0
  let back (i j : ℕ) : ℤ :=
    if j < i then b i * away n a i * (t i j * b j * u (i-j)) else 0
  have r (i : ℕ) : b i * away n a i * row n b u t i =
      (∑ j ∈ range n, term i j) - ∑ j ∈ range n, back i j := by
    simp only [row, term, back, mul_sum, mul_sub, mul_ite, mul_zero, sum_sub_distrib]
  simp_rw [r]
  rw [sum_sub_distrib, sum_comm (f := term), ← sum_sub_distrib, encode, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < i
  · simp only [term, back, ite_eq_left hj]
    have h := partial_fraction ha hu (mem_range.mp hi) hj
    calc
      _ = (S * D * others n a i j) * (t i j * b i * b j) := by ring
      _ = _ := by rw [← h]; ring
  simp [term, back, hj]

private theorem isolate {n : ℕ} {a b u : ℕ → ℤ} {t : Table}
    (e : ∑ i ∈ range n, b i * away n a i * row n b u t i = 0)
    (hab : ∀ i < n, IsCoprime (a i) (b i))
    (haa : ∀ i < n, ∀ j < n, i ≠ j → IsCoprime (a i) (a j))
    {i : ℕ} (hi : i < n) : a i ∣ row n b u t i := by
  have cop : IsCoprime (a i) (away n a i) := by
    apply IsCoprime.prod_right
    intro j hj
    exact haa i hi j (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
  apply ((hab i hi).mul_right cop).dvd_of_dvd_mul_left
  let f (j : ℕ) := b j * away n a j * row n b u t j
  have rest : a i ∣ ∑ j ∈ (range n).erase i, f j := by
    apply dvd_sum
    intro j hj
    have h : a i ∣ away n a j := dvd_prod_of_mem a
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_range.mpr hi⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have h := dvd_sub (dvd_zero (a i)) rest
  rw [← e, ← add_sum_erase _ f (mem_range.mpr hi), add_sub_cancel_right] at h
  exact h

private theorem digits_bound {B U : ℤ} (hb : 2 ≤ B)
    {k : ℕ} {f z : ℕ → ℤ} (hf : ∀ j < k, 0 < f j ∧ f j ≤ U)
    (hz : ∀ j < k, |z j| ≤ B - 1) :
    |∑ j ∈ range k, z j * B ^ j * f j| ≤ (B ^ k - 1) * U := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    apply (abs_add_le _ _).trans
    have p : |z k * B ^ k * f k| ≤ (B-1) * B ^ k * U := by
      rw [abs_mul, abs_mul, abs_of_pos (hf k k.lt_succ_self).1,
        abs_of_nonneg (show 0 ≤ B ^ k by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hz k k.lt_succ_self) (by positivity))
        (hf k k.lt_succ_self).2 (hf k k.lt_succ_self).1.le
        (mul_nonneg (by omega) (by positivity))
    have q := ih (fun j hj => hf j (by omega)) (fun j hj => hz j (by omega))
    linarith

theorem digits {B : ℤ} (hb : 2 ≤ B) {k : ℕ} {f z : ℕ → ℤ}
    (hf : ∀ j < k, 0 < f j) (hm : ∀ i j, i < j → j < k → f i ≤ f j)
    (hz : ∀ j < k, |z j| ≤ B - 1)
    (h : ∑ j ∈ range k, z j * B ^ j * f j = 0) :
    ∀ j < k, z j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ] at h
    have pos := hf k k.lt_succ_self
    have eq : z k = 0 := by
      by_contra hn
      have q := digits_bound hb
        (fun j hj => ⟨hf j (by omega), hm j k hj k.lt_succ_self⟩)
        (fun j hj => hz j (by omega))
      rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_mul, abs_mul,
        abs_of_pos pos, abs_of_nonneg (show 0 ≤ B ^ k by positivity)] at q
      have one : 1 ≤ |z k| := by have := abs_pos.mpr hn; omega
      have a := mul_le_mul_of_nonneg_right one (show 0 ≤ B ^ k * f k by positivity)
      linarith
    rw [eq, zero_mul, zero_mul, add_zero] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with p | rfl
    · exact ih (fun i hi => hf i (by omega)) (fun i u e r => hm i u e (by omega))
        (fun i hi => hz i (by omega)) h j p
    exact eq

def tag (n : ℕ) (B D : ℤ) (i : ℕ) : ℤ := 1 + D * B ^ n * (i+1 : ℤ)

def signal (n : ℕ) (B D : ℤ) (t : Table) : ℤ :=
  encode n (tag n B D) (fun j => B ^ j) t

private theorem separate {n : ℕ} {B D : ℤ}
    (hd : ∀ d : ℕ, 0 < d → d < n → (d : ℤ) ∣ D)
    {i j : ℕ} (hi : i < n) (hj : j < i) :
    IsCoprime (tag n B D i) (tag n B D j) := by
  have h : IsCoprime (tag n B D i) (D * B ^ n) :=
    isCoprime_one_left.add_mul_left_left (i+1 : ℤ)
  have h' : IsCoprime (tag n B D i) ((i-j : ℕ) : ℤ) :=
    h.of_isCoprime_of_dvd_right
      (dvd_mul_of_dvd_left (hd (i-j) (by omega) (by omega)) _)
  have hdif : tag n B D i - tag n B D j = (D * B ^ n) * ((i-j : ℕ) : ℤ) := by
    rw [Nat.cast_sub hj.le, tag, tag]
    ring
  have cp : IsCoprime (tag n B D i) (tag n B D i - tag n B D j) := by
    rw [hdif]
    exact h.mul_right h'
  obtain ⟨p,q,e⟩ := cp
  exact ⟨p+q, -q, by rw [← e]; ring⟩

private theorem clear_rows {n k : ℕ} {t : Table} {B D : ℤ} {u : ℕ → ℤ}
    (hb : 2 ≤ B) (hD : 0 < D)
    (hu : ∀ d : ℕ, 0 < d → d < n → (d : ℤ) * u d = D)
    (ht : ∀ i < n, ∀ j < i, |t i j| ≤ B-1)
    (hr : ∀ i < n, tag n B D i ∣ row n (fun j => B ^ j) u t i)
    (hk : k ≤ n) (rest : ∀ i, k ≤ i → i < n → ∀ j < i, t i j = 0) :
    ∀ i < n, ∀ j < i, t i j = 0 := by
  induction k with
  | zero => exact fun i hi => rest i (Nat.zero_le i) hi
  | succ k ih =>
    have kn : k < n := by omega
    let f (j : ℕ) := u (k-j)
    have prop (j : ℕ) (hj : j < k) : 0 < f j ∧ f j ≤ D := by
      have h : ((k-j : ℕ) : ℤ) * f j = D := hu (k-j) (by omega) (by omega)
      have a : 1 ≤ ((k-j : ℕ) : ℤ) := by omega
      have b : 0 < f j := by nlinarith
      exact ⟨b, by nlinarith⟩
    have mono (i j : ℕ) (h : i < j) (hj : j < k) : f i ≤ f j := by
      have he : ((k-i : ℕ) : ℤ) * f i = D := hu (k-i) (by omega) (by omega)
      have he' : ((k-j : ℕ) : ℤ) * f j = D := hu (k-j) (by omega) (by omega)
      have a : 0 < ((k-j : ℕ) : ℤ) := by omega
      have b : ((k-j : ℕ) : ℤ) ≤ ((k-i : ℕ) : ℤ) := by omega
      nlinarith [(prop i (by omega)).1]
    let term (j : ℕ) := t k j * B ^ j * f j
    have out : row n (fun j => B ^ j) u t k = -(∑ j ∈ range k, term j) := by
      let g (j : ℕ) := (if k < j then t j k * B ^ j * u (j-k) else 0) -
        (if j < k then t k j * B ^ j * u (k-j) else 0)
      have e : ∑ j ∈ range k, g j = ∑ j ∈ range n, g j := by
        apply sum_subset (range_mono kn.le)
        intro i hi hj
        rw [mem_range] at hi
        have h : ¬ i < k := fun p => hj (mem_range.mpr p)
        by_cases q : k < i
        · simp [g, rest i q hi k q, h]
        simp [g, h, q]
      change ∑ j ∈ range n, g j = _
      rw [← e, ← sum_neg_distrib]
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      simp [g, term, f, hj, not_lt.mpr hj.le]
    have small : |∑ j ∈ range k, term j| < tag n B D k := by
      apply (digits_bound hb prop (ht k kn)).trans_lt
      have hp := pow_le_pow_right₀ (show (1 : ℤ) ≤ B by omega) kn.le
      have xp : 0 ≤ D * B ^ n := by positivity
      unfold tag
      nlinarith [mul_nonneg xp (show (0 : ℤ) ≤ k by positivity)]
    have dv := hr k kn
    rw [out, dvd_neg] at dv
    have z : ∑ j ∈ range k, term j = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
      have h := small.trans_le (le_abs_self _)
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
      omega
    have hq := digits hb (fun i hi => (prop i hi).1) mono (ht k kn) z
    apply ih kn.le
    intro i hi he
    rcases hi.eq_or_lt with e | e
    · subst i
      exact hq
    exact rest i e he

theorem kernel {n : ℕ} {B D : ℤ} {t : Table} (hb : 2 ≤ B) (hD : 0 < D)
    (hd : ∀ d : ℕ, 0 < d → d < n → (d : ℤ) ∣ D)
    (ht : ∀ i < n, ∀ j < i, |t i j| ≤ B-1) (he : signal n B D t = 0) :
    ∀ i < n, ∀ j < i, t i j = 0 := by
  let u (d : ℕ) : ℤ := D / d
  have hu (d : ℕ) (p : 0 < d) (q : d < n) : (d : ℤ) * u d = D :=
    Int.mul_ediv_cancel' (hd d p q)
  have ha (i : ℕ) : tag n B D i = 1 + D * B ^ n * (i+1 : ℤ) := rfl
  have ab (i : ℕ) (hi : i < n) : IsCoprime (tag n B D i) (B ^ i) := by
    have h : IsCoprime (tag n B D i) (D * B ^ n) :=
      isCoprime_one_left.add_mul_left_left (i+1 : ℤ)
    exact h.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow B hi.le) _)
  have aa (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (ne : i ≠ j) :
      IsCoprime (tag n B D i) (tag n B D j) := by
    rcases ne.lt_or_gt with e | e
    · exact (separate hd hj e).symm
    exact separate hd hi e
  have e := expansion (fun j => B ^ j) t ha hu
  unfold signal at he
  rw [he, mul_zero] at e
  exact clear_rows hb hD hu ht (fun _ h => isolate e.symm ab aa h) le_rfl
    (fun i h h' => False.elim (by omega))

theorem recover {n : ℕ} {B D : ℤ} {t v : Table} (hb : 2 ≤ B) (hD : 0 < D)
    (hd : ∀ d : ℕ, 0 < d → d < n → (d : ℤ) ∣ D)
    (ht : ∀ i < n, ∀ j < i, 0 ≤ t i j ∧ t i j < B)
    (hv : ∀ i < n, ∀ j < i, 0 ≤ v i j ∧ v i j < B)
    (he : signal n B D t = signal n B D v) :
    ∀ i < n, ∀ j < i, t i j = v i j := by
  have eq : signal n B D (fun i j => t i j - v i j) = 0 := by
    rw [← sub_eq_zero] at he
    simp only [signal, encode, sub_mul, ← sum_sub_distrib] at he ⊢
    refine Eq.trans ?_ he
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    by_cases e : j < i <;> simp [e]
  have bound (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < i) : |t i j - v i j| ≤ B-1 := by
    have := ht i hi j hj
    have := hv i hi j hj
    rw [abs_le]
    omega
  exact fun i hi j hj => sub_eq_zero.mp (kernel hb hD hd bound eq i hi j hj)

end PairMatrix
end

theorem Conjectures.MathEncyclopedia.ProductPairRecovery :
  (by
  classical
  exact ∀ (n : ℕ) (B D : ℤ) (t v : ℕ → ℕ → ℤ), 2 ≤ B → 0 < D →
    (∀ d : ℕ, 0 < d → d < n → (d : ℤ) ∣ D) →
    (∀ i < n, ∀ j < i, 0 ≤ t i j ∧ t i j < B) →
    (∀ i < n, ∀ j < i, 0 ≤ v i j ∧ v i j < B) →
    let tag := fun (k : ℕ) => 1 + D * B ^ n * (k+1 : ℤ)
    let signal := fun (a : ℕ → ℕ → ℤ) =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if j < i then a i j * B^i * B^j *
          (∏ k ∈ ((Finset.range n).erase i).erase j, tag k) else 0
    signal t = signal v → ∀ i < n, ∀ j < i, t i j = v i j) := by
  intro n B D t v hb hd divides ht hv tag signal same
  exact PairMatrix.recover hb hd divides ht hv same

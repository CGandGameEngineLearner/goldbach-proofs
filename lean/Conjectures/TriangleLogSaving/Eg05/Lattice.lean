import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical

namespace EG05.Lattice

variable {A B C M : ℕ} {H : ℤ}

lemma cancel_coprime (h : C.Coprime A) {z : ℤ} (hz : (C : ℤ) ∣ A*z) :
    (C : ℤ) ∣ z := by
  rw [← Int.dvd_natAbs] at hz ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hz
  exact Int.natCast_dvd_natCast.mpr (h.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hz))

lemma cross {b f g b' f' g' : ℕ} (hu : C ∣ B) (hc : C.Coprime A)
    (h : (A : ℤ)*f - B*g = H*b) (h' : (A : ℤ)*f' - B*g' = H*b') :
    (C : ℤ) ∣ (f:ℤ)*b' - f'*b := by
  apply cancel_coprime hc
  have he : (A:ℤ) * ((f:ℤ)*b' - f'*b) = B * ((g:ℤ)*b' - g'*b) := by
    linear_combination (b':ℤ)*h - (b:ℤ)*h'
  rw [he]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hu) _

lemma narrow_equal {b b' d : ℕ} (h : (d : ℤ) ∣ (b:ℤ) - b')
    (hb : M < 2*b ∧ b ≤ M) (hb' : M < 2*b' ∧ b' ≤ M) (hd : M < 2*d) :
    b = b' := by
  have : (b:ℤ) - b' = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

lemma parallel_equal {b b' f f' d u : ℕ} (hc : d.Coprime u)
    (hb : M < 2*b ∧ b ≤ M) (hb' : M < 2*b' ∧ b' ≤ M) (hd : M < 2*d)
    (he : (f:ℤ)*d - u*b = (f':ℤ)*d - u*b') :
    b = b' ∧ f = f' := by
  have hv : (d : ℤ) ∣ (u:ℤ)*((b:ℤ)-b') := by
    use (f:ℤ) - f'
    linear_combination -he
  have e := narrow_equal (cancel_coprime hc hv) hb hb' hd
  subst b'
  have : (f:ℤ)*d = (f':ℤ)*d := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by exact_mod_cast this)⟩

variable {ι : Type*}

lemma card_multiples {S : Finset ι} {f : ι → ℤ} {D : ℕ} (hc : 0 < C)
    (hb : ∀ i ∈ S, (f i).natAbs ≤ D)
    (hd : ∀ i ∈ S, (C : ℤ) ∣ f i) (hi : Set.InjOn f ↑S) :
    C*S.card ≤ 2*D+C := by
  let R := D / C
  let g := fun i => f i / (C : ℤ)
  have he (i) (h : i ∈ S) : g i * C = f i := Int.ediv_mul_cancel (hd i h)
  have hm : Set.MapsTo g ↑S ↑(Icc (-(R:ℤ)) (R:ℤ)) := by
    intro i h
    have h' : (g i).natAbs ≤ R := by
      apply (Nat.le_div_iff_mul_le hc).mpr
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using (show (g i * C).natAbs ≤ D by
        rw [he i h]; exact hb _ h)
    exact mem_Icc.mpr (by omega)
  have hi' : Set.InjOn g ↑S := by
    intro i h j h' e
    exact hi h h' (by rw [← he i h, ← he j h', e])
  have h := card_le_card_of_injOn g hm hi'
  rw [Int.card_Icc] at h
  refine (Nat.mul_le_mul_left C (show S.card ≤ 2*R+1 by omega)).trans ?_
  rw [Nat.mul_add, Nat.mul_one, show C*(2*R) = 2*(R*C) by ring]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)) _

/-- Project primitive solutions to signed determinants against any one solution. -/
theorem triples {S : Finset ι} (b f g : ι → ℕ) (hc : 0 < C) (hu : C ∣ B)
    (hB : 0 < B) (ha : C.Coprime A)
    (heq : ∀ i ∈ S, (A : ℤ)*f i - B*g i = H*b i)
    (hb : ∀ i ∈ S, M < 2*b i ∧ b i ≤ M)
    (hf : ∀ i ∈ S, f i ≤ M) (hcop : ∀ i ∈ S, (b i).Coprime (f i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, b i = b j → f i = f j → g i = g j → i = j) :
    C*S.card ≤ 4*M^2+C := by
  rcases S.eq_empty_or_nonempty with rfl|⟨r,hr⟩
  · simp
  let Δ := fun i => (f i : ℤ)*b r - (f r:ℤ)*b i
  rw [show 4*M^2 = 2*(M*M + M*M) by ring]
  apply card_multiples (f := Δ) hc
  · intro i hi
    exact (Int.natAbs_sub_le _ _).trans (by
      simp only [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul (hf _ hi) (hb _ hr).2)
        (Nat.mul_le_mul (hf _ hr) (hb _ hi).2))
  · intro i hi
    exact cross hu ha (heq _ hi) (heq _ hr)
  · intro i hi j hj e
    obtain ⟨eb,ef⟩ := parallel_equal (hcop _ hr) (hb _ hi) (hb _ hj) (hb _ hr).1 e
    apply hinj _ hi _ hj eb ef
    have h1 := heq _ hi
    rw [eb, ef] at h1
    have eq : (B:ℤ)*g i = (B:ℤ)*g j := by linarith only [h1,heq _ hj]
    exact Nat.eq_of_mul_eq_mul_left hB (by exact_mod_cast eq)


lemma small_product {p q r α : ℕ} (hα : 0 < α)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hl : α < p)
    (h1 : p ≠ q) (h2 : p ≠ r) :
    p.Coprime (α*(q*r)) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hα hl)).mul_right
    (((Nat.coprime_primes hp hq).mpr h1).mul_right ((Nat.coprime_primes hp hr).mpr h2))

def extra (p q : ℕ) := if p = q then 1 else q

lemma extra_dvd (p q : ℕ) : extra p q ∣ q := by
  unfold extra
  split <;> simp

lemma extra_pos {p q : ℕ} (hq : 0 < q) : 0 < extra p q := by
  unfold extra
  split <;> omega

lemma extra_coprime {p q r α : ℕ} (hα : 0 < α)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hl : α < q) (h : q ≠ r) :
    (extra p q).Coprime (α*(p*r)) := by
  unfold extra
  split
  · simp
  · exact small_product hα hq hp hr hl (by omega) h

lemma collision_dvd {p b f g : ℕ} (hp : p ∣ A) (hp' : p ∣ B)
    (hc : p.Coprime b) (he : (A : ℤ)*f - B*g = H*b) :
    (p:ℤ) ∣ H := by
  apply cancel_coprime hc
  rw [mul_comm, ← he]
  exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp') _)

lemma nonzero_difference {b f g : ℕ} (hh : H ≠ 0) (hb : 0 < b)
    (hf : M < 2*f ∧ f ≤ M) (hg : M < 2*g ∧ g ≤ M) (hm : M < 2*b)
    (hc : b.Coprime A) (he : (A : ℤ)*f - B*g = H*b) :
    A ≠ B := by
  intro h
  subst B
  have ht : (b : ℤ) ∣ (A:ℤ)*((f:ℤ)-g) := by
    rw [mul_sub,he]
    exact dvd_mul_left _ _
  rw [narrow_equal (cancel_coprime hc ht) hf hg hm,sub_self] at he
  exact (mul_ne_zero hh (by omega : (b:ℤ) ≠ 0)) he.symm

end EG05.Lattice

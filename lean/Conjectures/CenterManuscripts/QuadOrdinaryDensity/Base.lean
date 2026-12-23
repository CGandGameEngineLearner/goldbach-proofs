import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/- Apache-2.0. Uses the community theorem QuadDujellaCriterion by ustc-major.
The covering argument follows Taoyu Zhu, revision cb90d9b7bb, final appendices. -/
namespace OrdinaryQ

def Q (m : ℕ) (b : ℤ) : Prop :=
  ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧
    (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) *
    (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) +
    (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2)

def V (m : ℕ) := ∀ z : ℤ, Q m (z^2)

def Row (l : ℕ) (h g : ℤ) : Prop :=
  (2 : ℤ) ∣ h - g ∧
  ((8 ∣ l ∧ ((16 : ℤ) ∣ h - g ∨ (16 : ℤ) ∣ h - 9 * g)) ∨
    (3 ∣ l ∧ (3 : ℤ) ∣ h - g) ∨ (9 ∣ l ∧ (9 : ℤ) ∣ h) ∨
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ l ∧
      (p : ℤ) ∣ (h - g) * (h - 9 * g) * (9 * h - g))

/- The final module supplies this input from QuadDujellaCriterion. -/
structure Criterion : Prop where
  value : ∀ (m : ℕ) (b : ℤ), 0 < m →
    (Q m b ↔ ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (g : ℤ) ∣ b ∧ Row (m/g) (b/g) g)

theorem rows (crit : Criterion) {m : ℕ} (hm : 0 < m) (b : ℤ) :
    Q m b ↔ ∃ (g l : ℕ) (h : ℤ), m = g*l ∧ b = g*h ∧ Row l h g := by
  have H : Q m b ↔ ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (g : ℤ) ∣ b ∧
      Row (m/g) (b/g) g := crit.value m b hm
  rw [H]
  constructor
  · rintro ⟨g, _, hg, hb, hr⟩
    exact ⟨g, _, _, (Nat.mul_div_cancel' hg).symm, (Int.mul_ediv_cancel' hb).symm, hr⟩
  · rintro ⟨g,l,h,rfl,rfl,hr⟩
    have hg : 0 < g := Nat.pos_of_mul_pos_right hm
    refine ⟨g, hg, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
    rwa [Nat.mul_div_cancel_left _ hg, Int.mul_ediv_cancel_left _ (by positivity : (g:ℤ) ≠ 0)]

theorem even_row {z h : ℤ} {g : ℕ} (hz : 2 ∣ z) (he : z^2 = (g:ℤ)*h)
    (hp : (2:ℤ) ∣ h - g) : 2 ∣ g ∧ 2 ∣ h := by
  have hd : (2:ℤ) ∣ (g:ℤ)*h := he ▸ dvd_pow hz (by decide : 2 ≠ 0)
  rcases Int.prime_two.dvd_mul.mp hd with hd|hd <;> omega

theorem odd_fail (crit : Criterion) {m : ℕ} (hm : 0 < m) (hv : V m) : 2 ∣ m := by
  obtain ⟨g,l,h,rfl,he,hr⟩ := (rows crit hm _).mp (hv 0)
  exact dvd_mul_of_dvd_left (even_row (dvd_zero _) he hr.1).1 _

theorem odd_sq {x : ℤ} (hx : ¬ 2 ∣ x) : (8:ℤ) ∣ x^2-1 := by
  have : (2:ℤ) ∣ x-1 := by omega
  obtain ⟨k,hk⟩ := this
  have he : x = 2*k+1 := by omega
  rcases (show (2:ℤ) ∣ k ∨ 2 ∣ k+1 by omega) with ⟨j,hj⟩|⟨j,hj⟩
  · exact ⟨j*(k+1), by rw [he, hj]; ring⟩
  · exact ⟨k*j, by rw [he]; linear_combination 4*k*hj⟩

theorem two_row (crit : Criterion) {m g : ℕ} (hm : 0 < m) (hg : 8*g ∣ m) (z : ℤ)
    (hd : (16:ℤ) ∣ (g:ℤ)*(z^2-1)) : Q m (((g:ℤ)*z)^2) := by
  obtain ⟨l,rfl⟩ := hg
  rw [rows crit hm]
  refine ⟨g,8*l,g*z^2,by ring,by ring,?_,Or.inl ⟨dvd_mul_right _ _,Or.inl ?_⟩⟩
  all_goals rw [mul_sub, mul_one] at hd; omega

theorem odd_root (crit : Criterion) {m : ℕ} (hm : 0 < m) (h : 8 ∣ m) {z : ℤ} (hz : ¬ 2 ∣ z) :
    Q m (z^2) := by
  have hs := odd_sq hz
  refine (rows crit hm _).mpr ⟨1,m,z^2,by simp,by simp,?_,Or.inl ⟨h,?_⟩⟩ <;>
    norm_num <;> omega

theorem easy_root (crit : Criterion) {m : ℕ} (hm : 0 < m) {z : ℤ} (hz : 2 ∣ z)
    (h : (16 ∣ m ∧ ¬ 4 ∣ z) ∨ (32 ∣ m ∧ ¬ 8 ∣ z) ∨
      (64 ∣ m ∧ ¬ 16 ∣ z) ∨ 128 ∣ m) : Q m (z^2) := by
  by_cases h4 : 4 ∣ z
  · by_cases h8 : 8 ∣ z
    · by_cases h16 : 16 ∣ z
      · obtain ⟨w,rfl⟩ := h16
        exact two_row crit (g:=16) hm (by norm_num; omega) w (by simp)
      obtain ⟨w,rfl⟩ := h8
      apply two_row crit (g:=8) hm (by norm_num; omega) w
      have hw := odd_sq (x:=w) (by omega)
      norm_num
      omega
    obtain ⟨w,rfl⟩ := h4
    apply two_row crit (g:=4) hm (by norm_num; omega) w
    have hw := odd_sq (x:=w) (by omega)
    norm_num
    omega
  obtain ⟨w,rfl⟩ := hz
  apply two_row crit (g:=2) hm (by norm_num; omega) w
  have hw := odd_sq (x:=w) (by omega)
  norm_num
  omega

theorem high (crit : Criterion) {m : ℕ} (hm : 0 < m) (h : 128 ∣ m) : V m := by
  intro z
  by_cases hz : 2 ∣ z
  · exact easy_root crit hm hz (by tauto)
  exact odd_root crit hm (by omega) hz

end OrdinaryQ


import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.RationalOrbits
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Tree
open Local Finset

/-- Two disjoint projective charts: (1,x mod π^r) and (πy mod π^r,1).
At r=0 there is just the central vertex. -/
def Sphere (q : ℕ) : ℕ → Type
  | 0 => Unit
  | r+1 => (Fin (r+1) → Fin q) ⊕ (Fin r → Fin q)

def finiteSphere (q : ℕ) (r : ℕ) : Fintype (Sphere q r) := by
  cases r <;> simp only [Sphere] <;> infer_instance

def size (q r : ℕ) := @Fintype.card (Sphere q r) (finiteSphere q r)

theorem origin (q : ℕ) : size q 0 = 1 := by
  change Fintype.card Unit = 1
  simp

theorem branching (q r : ℕ) : size q (r+1) = (q+1)*q^r := by
  change Fintype.card ((Fin (r+1) → Fin q) ⊕ (Fin r → Fin q)) = _
  simp [pow_succ]
  ring

/-- The parity of the centre specifies which vertex type parametrizes G/K. -/
def orbital (q k m c : ℕ) : ℤ :=
  ∑ r ∈ range (k+m+1), if r % 2 = c ∧ r-k = m then (size q r : ℤ) else 0

def stable (q k m : ℕ) := orbital q k m 0 + orbital q k m 1
def twisted (q k m : ℕ) := orbital q k m 0 - orbital q k m 1

theorem unit_rec (q k c : ℕ) :
    orbital q (k+1) 0 c = orbital q k 0 c +
      if (k+1) % 2 = c then ((q:ℤ)+1)*q^k else 0 := by
  simp only [orbital,Nat.add_zero]
  rw [sum_range_succ, branching]
  congr 1
  · apply sum_congr rfl
    intro r hr
    have h := mem_range.mp hr
    simp [Nat.sub_eq_zero_of_le (show r ≤ k by omega),
      Nat.sub_eq_zero_of_le (show r ≤ k+1 by omega)]
  · simp

theorem shell (q k m c : ℕ) :
    orbital q k (m+1) c = if (k+m+1) % 2 = c then ((q:ℤ)+1)*q^(k+m) else 0 := by
  unfold orbital
  rw [sum_range_succ, sum_eq_zero]
  · simp [← Nat.add_assoc, branching, show k+m+1-k = m+1 by omega]
  · intro r hr
    have h := mem_range.mp hr
    simp [show r-k ≠ m+1 by omega]

theorem stable_unit (q k : ℕ) :
    stable q k 0 = 1 + ((q:ℤ)+1) * ∑ r ∈ range k, (q:ℤ)^r := by
  induction k with
  | zero => simp [stable,orbital,origin]
  | succ k ih =>
    unfold stable at *
    rw [unit_rec,unit_rec,sum_range_succ]
    rcases (show (k+1) % 2 = 0 ∨ (k+1) % 2 = 1 by omega) with h|h <;>
      simp [h] <;> linear_combination ih

theorem sign (r : ℕ) : (-1:ℤ)^r = if r % 2 = 0 then 1 else -1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,ih]
    split_ifs <;> omega

theorem twisted_unit (q k : ℕ) : twisted q k 0 = (-(q:ℤ))^k := by
  induction k with
  | zero => simp [twisted,orbital,origin]
  | succ k ih =>
    unfold twisted at *
    rw [unit_rec,unit_rec,pow_succ]
    simp only [neg_eq_neg_one_mul (q:ℤ), mul_pow,sign] at ih ⊢
    split_ifs at * <;> first | omega | linear_combination ih

theorem stable_shell (q k m : ℕ) : stable q k (m+1) = ((q:ℤ)+1)*q^(k+m) := by
  unfold stable
  rw [shell,shell]
  split_ifs <;> omega

theorem twisted_shell (q k m : ℕ) :
    twisted q k (m+1) = (-(q:ℤ))^k * ((-1:ℤ)^(m+1) * ((q:ℤ)+1) * q^m) := by
  unfold twisted
  rw [shell,shell,neg_eq_neg_one_mul (q:ℤ), mul_pow, pow_add]
  have e : (-1:ℤ)^k * (-1)^(m+1) = (-1)^(k+m+1) := by rw [← pow_add, Nat.add_assoc]
  rw [show (-1:ℤ)^k * (q:ℤ)^k * ((-1)^(m+1) * (q+1) * (q:ℤ)^m) =
    ((-1:ℤ)^k * (-1)^(m+1)) * ((q+1)*(q:ℤ)^k*q^m) by ring,e,sign]
  split_ifs <;> first | omega | ring

variable {F : Type} [Field F] {E : UnramifiedQuad F}

/-- Choice of finite digit lifts. -/
structure Digits (E : UnramifiedQuad F) (q : ℕ) where
  lift : ∀ n, (Fin n → Fin q) → F
  integral : ∀ n x, lift n x = 0 ∨ 0 ≤ E.v (lift n x)
  distinct : ∀ n x y, x ≠ y → lift n x ≠ lift n y ∧ E.v (lift n x - lift n y) < n
  complete : ∀ n t, t = 0 ∨ 0 ≤ E.v t → ∃ x, t = lift n x ∨ n ≤ E.v (t - lift n x)

variable {q : ℕ} (D : Digits E q)

def line : ∀ r, Sphere q r → F × F
  | 0, _ => (1,0)
  | r+1, .inl x => (1,D.lift (r+1) x)
  | r+1, .inr y => ((E.pi : F)*D.lift r y,1)

theorem primitive (r : ℕ) (x : Sphere q r) :
    Primitive E.v (line D r x).1 (line D r x).2 := by
  cases r with
  | zero => exact Or.inl ⟨one_ne_zero,E.v_one,Or.inl rfl⟩
  | succ r =>
    change (Fin (r+1) → Fin q) ⊕ (Fin r → Fin q) at x
    cases x with
    | inl x => exact Or.inl ⟨one_ne_zero,E.v_one,D.integral _ x⟩
    | inr y =>
      refine Or.inr ⟨one_ne_zero,E.v_one,?_⟩
      change (E.pi:F)*D.lift r y = 0 ∨ 0 ≤ E.v ((E.pi:F)*D.lift r y)
      by_cases hy : D.lift r y = 0
      · exact Or.inl (by rw [hy,mul_zero])
      · have h := (D.integral r y).resolve_left hy
        right
        rw [E.add _ _ E.pi.ne_zero hy,E.uniformizer]
        omega

variable (z : RegularElement E)

/-- Last common ancestor via the projective congruence criterion. -/
def common (r : ℕ) (x : Sphere q r) : ℕ :=
  min r (E.v (z.wedge (line D r x).1 (line D r x).2)).toNat

def distance (r : ℕ) (x : Sphere q r) := 2*(r-common D z r x)

theorem displacement (r : ℕ) (x : Sphere q r) :
    distance D z r x = 2 * (r-z.k) := by
  unfold distance common
  rw [(z.wedge_depth (primitive D r x)).2]
  omega

theorem fixed_ball (r : ℕ) (x : Sphere q r) : distance D z r x = 0 ↔ r ≤ z.k := by
  rw [displacement]
  omega

def level (m c r : ℕ) : ℤ :=
  letI := finiteSphere q r
  ∑ x : Sphere q r, if r % 2 = c ∧ distance D z r x = 2*m then (1:ℤ) else 0

theorem outside (m c r : ℕ) (h : z.k+m < r) : level D z m c r = 0 := by
  simp [level,displacement,show 2*(r-z.k) ≠ 2*m by omega]

theorem count (m c : ℕ) : (∑ r ∈ range (z.k+m+1), level D z m c r) =
    orbital q z.k m c := by
  apply sum_congr rfl
  intro r _
  simp only [level, displacement, Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]
  split <;> simp_all [size]

end Tree

end LanglandsGroups.EndoscopyLGroup

import Conjectures.Collatz.BasinAnchor.Depth

open Finset
noncomputable section
namespace AnchorFusion

/-- A label records both the slope exponent and the endpoint. -/
abbrev Lab := ℕ × ℕ

def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2

def U (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n

def Q (n x : ℕ) := ∑ i ∈ range n, U i x % 2

def label (n x : ℕ) : Lab := (Q n x, U n x)

def advance (p : Lab) : Lab := (p.1 + p.2 % 2, T p.2)

def high (p : Lab) : Lab := (p.1, p.2 + 3^p.1)

lemma U_step (n x : ℕ) : U (n+1) x = T (U n x) := rfl

lemma Q_step (n x : ℕ) : Q (n+1) x = Q n x + U n x % 2 :=
  sum_range_succ _ _

lemma label_step (n x : ℕ) : label (n+1) x = advance (label n x) := by
  simp only [label,Q_step,U_step,advance]

lemma label_fwd {n m x y : ℕ} (hn : n ≤ m) (he : label n x = label n y) :
    label m x = label m y := by
  induction m,hn using Nat.le_induction with
  | base => exact he
  | succ j h ih => rw [label_step,label_step,ih]

lemma Q_le (n x : ℕ) : Q n x ≤ n := by
  induction n with
  | zero => simp [Q]
  | succ n ih => rw [Q_step]; omega

lemma U_le (n x : ℕ) : U n x ≤ 2^n * x := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U_step,T,pow_succ]
    rw [mul_right_comm]
    split <;> omega

lemma label_shift (n x w : ℕ) :
    Q n (x + 2^n*w) = Q n x ∧ U n (x + 2^n*w) = U n x + 3^(Q n x)*w := by
  induction n generalizing w with
  | zero => simp [Q,U]
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (2*w)
    rw [Q_step,Q_step,U_step,U_step,pow_succ,mul_assoc,h1,h2]
    rw [show 3^Q n x * (2*w) = 2 * (3^Q n x * w) by ring]
    constructor
    · omega
    · have step (a b : ℕ) : T (a + 2*b) = T a + 3^(a % 2)*b := by
        unfold T
        split_ifs
        · rw [show a % 2=0 by omega,pow_zero,one_mul]
          omega
        · omega
        · omega
        · rw [show a % 2=1 by omega,pow_one]
          omega
      rw [step,pow_add]
      ring

lemma label_high (n x : ℕ) : label n (x + 2^n) = high (label n x) := by
  have e := label_shift n x 1
  simp only [mul_one] at e
  simp only [label,high,e.1,e.2]

def dev (k x y : ℕ) : ℤ := (y:ℤ) - (3:ℤ)^k * x

def encode (p q : Lab) : St :=
  if p.1 ≤ q.1 then pack (q.1-p.1) (dev (q.1-p.1) p.2 q.2)
  else pack (p.1-q.1) (dev (p.1-q.1) q.2 p.2)

lemma encode_symm (p q : Lab) : encode p q = encode q p := by
  rcases p with ⟨a,x⟩
  rcases q with ⟨b,y⟩
  rcases lt_trichotomy a b with e|e|e
  · simp [encode,e.le,not_le.mpr e]
  · subst b
    simp [encode,dev,pack,abs_sub_comm]
  · simp [encode,e.le,not_le.mpr e]

lemma encode_eq (a k x y : ℕ) : encode (a,x) (a+k,y) = pack k (dev k x y) := by
  simp [encode]

lemma encode_raw (a k x y : ℕ) (h : k = 0 → x ≤ y) :
    encode (a,x) (a+k,y) = ⟨k,dev k x y⟩ := by
  rw [encode_eq,pack]
  split
  · subst k
    have hxy := h rfl
    rw [abs_of_nonneg (by simp [dev,hxy])]
  · rfl

lemma code_live (p q : Lab) (h : q ≠ p) : live (encode p q) = 1 := by
  rcases p with ⟨a,x⟩
  rcases q with ⟨b,y⟩
  rcases lt_trichotomy a b with e|e|e
  · simp [encode,e.le,live,pack,Nat.sub_ne_zero_of_lt e]
  · subst b
    have hxy : y ≠ x := by intro e; apply h; rw [e]
    simp [encode,dev,pack,live,hxy,sub_eq_zero]
  · simp [encode,not_le.mpr e,live,pack,Nat.sub_ne_zero_of_lt e]

lemma dev_high (a k x y : ℕ) :
    dev k (x+3^a) (y+3^(a+k)) = dev k x y := by
  unfold dev
  push_cast
  rw [pow_add]
  ring

lemma dev_parity (k x y : ℕ) :
    dev k x y % 2 = 0 ↔ x % 2 = y % 2 := by
  unfold dev
  have h : ((3:ℤ)^k * x) % 2 = (x:ℤ) % 2 := by
    rw [Int.mul_emod,three_rem,one_mul,Int.emod_emod]
  omega

lemma T_even {x : ℕ} (h : x % 2 = 0) : 2 * (T x : ℤ) = x := by
  rw [T,ite_eq_left h]
  omega

lemma T_odd {x : ℕ} (h : x % 2 = 1) : 2 * (T x : ℤ) = 3*x + 1 := by
  rw [T,ite_eq_right (by omega)]
  omega

lemma half_dev {a b : ℤ} (h : 2*a = b) : a = b/2 := by omega

end AnchorFusion
end

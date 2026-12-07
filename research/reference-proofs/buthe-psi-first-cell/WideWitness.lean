import WidePrimeCheck
import ShortFibers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven.Extended

def readMu (n : ℕ) : Option ℤ :=
  if 0 < n ∧ n ≤ R then some (muValue n) else if widePrime n then some (-1) else none

def wideMu (n w : ℕ) : Option ℤ :=
  if 8192 ≤ w then
    let p := w-8192
    if 1<p ∧ n%(p*p)=0 then some 0 else none
  else
    let a := max 1 w
    let b := n/a
    if n%a=0 ∧ a.gcd b=1 then do
      let x ← readMu a
      let y ← readMu b
      return x*y
    else none

theorem readMu_sound (mu : ∀ n, 0<n → n ≤ R → muValue n=μ n)
    (prime : ∀ p, widePrime p=true → p.Prime)
    {n : ℕ} {z : ℤ} (h : readMu n=some z) : z=μ n := by
  unfold readMu at h
  split at h
  · rename_i le
    exact (Option.some.inj h).symm.trans (mu n le.1 le.2)
  · split at h
    · rename_i hp
      exact (Option.some.inj h).symm.trans (moebius_apply_prime (prime n hp)).symm
    · contradiction

theorem wideMu_sound (mu : ∀ n, 0<n → n ≤ R → muValue n=μ n)
    (prime : ∀ p, widePrime p=true → p.Prime)
    {n w : ℕ} {z : ℤ} (h : wideMu n w=some z) : z=μ n := by
  unfold wideMu at h
  split at h
  · dsimp only at h
    split at h
    · rename_i sq
      obtain rfl := Option.some.inj h
      symm; apply moebius_eq_zero_of_not_squarefree
      intro sf
      have unit := Nat.isUnit_iff.mp (sf (w-8192) (Nat.dvd_of_mod_eq_zero sq.2))
      omega
    · contradiction
  · dsimp only at h
    split at h
    · rename_i divis
      let a := max 1 w
      let b := n/a
      have eq : a*b=n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero divis.1)
      have cp : a.Coprime b := divis.2
      cases x : readMu a with
      | none => change (do let t ← readMu a; let u ← readMu b; return t*u)=some z at h; simp [x] at h
      | some t =>
        cases y : readMu b with
        | none => change (do let t ← readMu a; let u ← readMu b; return t*u)=some z at h; simp [x,y] at h
        | some u =>
          change (do let t ← readMu a; let u ← readMu b; return t*u)=some z at h
          simp [x,y] at h
          exact h ▸ (show t*u=μ n from calc
            _ = μ a*μ b := congrArg₂ (·*·) (readMu_sound mu prime x) (readMu_sound mu prime y)
            _ = μ (a*b) := (isMultiplicative_moebius.map_mul_of_coprime cp).symm
            _ = μ n := congrArg _ eq)
    · contradiction

def wideSum (a : ℕ) : ℕ→ℕ→Option ℤ
  | 0,_ => some 0
  | n+1,w => do
    let t ← wideMu (a+n+1) (w%16384)
    let z ← wideSum a n (w >>> 14)
    return z+t

def WidePiece (a n : ℕ) (z : ℤ) : Prop :=
  ∀ (mu : ∀ k, 0<k → k ≤ R → muValue k=μ k)
    (pr : ∀ p, widePrime p=true → p.Prime), z=mertens (a+n)-mertens a

theorem wide_piece {a n w : ℕ} {z : ℤ} (h : wideSum a n w=some z) : WidePiece a n z := by
  intro mu pr
  induction n generalizing w z with
  | zero => simpa using (Option.some.inj h).symm
  | succ n ih =>
    simp only [wideSum] at h
    cases e : wideMu (a+n+1) (w%16384) with
    | none => simp [e] at h
    | some v =>
      cases f : wideSum a n (w >>> 14) with
      | none => simp [e,f] at h
      | some t =>
        simp [e,f] at h
        have inc : mertens (a+n+1)=mertens (a+n)+μ (a+n+1) := sum_Ioc_succ_top (Nat.zero_le _) _
        rw [←h,ih f,wideMu_sound mu pr e,show a+(n+1)=a+n+1 by omega,inc]; abel

theorem wide_join {a n m : ℕ} {z w : ℤ}
    (h : WidePiece a n z) (k : WidePiece (a+n) m w) : WidePiece a (n+m) (z+w) := by
  intro mu pr
  rw [h mu pr,k mu pr,Nat.add_assoc]; abel

end ButheAnchor.Seven.Extended

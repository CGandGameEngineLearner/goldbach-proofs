import WeightLink
import DiagonalCheck

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

def localMu (n p : ℕ) : Option ℤ :=
  if p=0 then if primeBit n then some (-1) else none
  else if primeBit p && (n%p==0) then
    if (n/p)%p=0 then some 0
    else if 0 < n/p ∧ n/p ≤ R then some (-muValue (n/p)) else none
  else none

theorem localMu_sound (mu : ∀ n, 0<n → n ≤ R → muValue n=μ n)
    {n p : ℕ} {c : ℤ} (h : localMu n p=some c) : c=μ n := by
  unfold localMu at h
  split at h
  · split at h
    · rename_i pr
      simpa only [moebius_apply_prime (primeBit_sound pr)] using (Option.some.inj h).symm
    · contradiction
  · split at h
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      have hp := primeBit_sound ok.1
      have dvd := Nat.dvd_of_mod_eq_zero ok.2
      have e := Nat.mul_div_cancel' dvd
      split at h
      · rename_i sq
        obtain rfl := Option.some.inj h
        symm; apply moebius_eq_zero_of_not_squarefree
        intro hs; apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
        simpa only [e] using Nat.mul_dvd_mul_left p (Nat.dvd_of_mod_eq_zero sq)
      · rename_i sq
        split at h
        · rename_i lim
          obtain rfl := Option.some.inj h
          have cop := hp.coprime_iff_not_dvd.mpr (show ¬p∣n/p from fun z => sq (Nat.mod_eq_zero_of_dvd z))
          rw [mu _ lim.1 lim.2,←e,isMultiplicative_moebius.map_mul_of_coprime cop,moebius_apply_prime hp]
          simp [e]
        · contradiction
    · contradiction

def fiberSum (a : ℕ) : ℕ → ℕ → Option ℤ
  | 0,_ => some 0
  | n+1,w => do
    let t ← localMu (a+n+1) (w%2048)
    let s ← fiberSum a n (w >>> 11)
    return s+t

theorem fiberSum_sound (mu : ∀ n, 0<n → n ≤ R → muValue n=μ n)
    {a n w : ℕ} {c : ℤ} (ok : fiberSum a n w=some c) : c=mertens (a+n)-mertens a := by
  induction n generalizing w c with
  | zero => simpa [fiberSum] using (Option.some.inj ok).symm
  | succ n ih =>
    simp only [fiberSum] at ok
    cases v : localMu (a+n+1) (w%2048) with
    | none => simp [v] at ok
    | some z =>
      cases v' : fiberSum a n (w >>> 11) with
      | none => simp [v,v'] at ok
      | some z' =>
        simp [v,v'] at ok
        have nextM : mertens (a+n+1)=mertens (a+n)+μ (a+n+1) := sum_Ioc_succ_top (Nat.zero_le _) _
        rw [←ok,ih v',localMu_sound mu v,show a+(n+1)=a+n+1 by omega,nextM]; abel

def fiberOK (q w : ℕ) : Bool :=
  let a := A/(q+1)
  fiberSum a (A/q-a) w == some (largeValue q-largeValue (q+1))
def FiberTruth (q : ℕ) := largeValue q-largeValue (q+1)=mertens (A/q)-mertens (A/(q+1))
def fiberRun : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => true
  | n+1,q,w => fiberOK q (w%8589934592) && fiberRun n (q+1) (w >>> 33)
def FiberWitness (q : ℕ) := ∃ w, fiberOK q w=true

theorem fiber_run_sound {q n w : ℕ} (h : fiberRun n q w=true) :
    Span FiberWitness q (q+n) := by
  induction n generalizing q w with
  | zero => intro i l u; omega
  | succ n ih =>
    simp only [fiberRun,Bool.and_eq_true] at h
    intro i l u
    by_cases eq : i=q
    · exact eq ▸ ⟨_,h.1⟩
    · exact ih h.2 i (by omega) (by omega)

theorem fiber_truth (mu : ∀ n, 0<n → n ≤ R → muValue n=μ n)
    {q : ℕ} (pos : 0<q) (h : FiberWitness q) : FiberTruth q := by
  obtain ⟨w,hit⟩ := h
  simp only [fiberOK,beq_iff_eq] at hit
  have le : A/(q+1) ≤ A/q := Nat.div_le_div_left (by omega) pos
  have step := fiberSum_sound mu hit
  unfold FiberTruth
  simpa only [Nat.add_sub_of_le le] using step

end ButheAnchor.Seven

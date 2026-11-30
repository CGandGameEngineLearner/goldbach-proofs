import WideWitness

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven.Extended

def Seen (x : ℕ) := A/(A/x)=x → largeValue (A/x)=mertens x
def sampleOK (x : ℕ) (z : ℤ) := !(A/(A/x)==x) || (largeValue (A/x)==z)

def wideScan : ℕ→ℕ→ℕ→ℤ→Option ℤ
  | 0,_,_,v => some v
  | len+1,a,w,v => do
    let m ← wideMu (a+1) (w%16384)
    let next := v+m
    if sampleOK (a+1) next then wideScan len (a+1) (w >>> 14) next else none

def ScanCert (a n : ℕ) (v z : ℤ) : Prop := ∀
    (_ : ∀ k, 0<k → k ≤ R → muValue k=μ k)
    (_ : ∀ p, widePrime p=true → p.Prime),
    v=mertens a → z=mertens (a+n) ∧ ∀ x, a < x → x ≤ a+n → Seen x

theorem scan_cert {a n w : ℕ} {v z : ℤ} (ok : wideScan n a w v=some z) : ScanCert a n v z := by
  intro mu pr base
  induction n generalizing a w v with
  | zero =>
    exact ⟨(Option.some.inj ok).symm.trans base,fun _ l h => by omega⟩
  | succ n ih =>
    simp only [wideScan] at ok
    cases h : wideMu (a+1) (w%16384) with
    | none => simp [h] at ok
    | some u =>
      simp only [h] at ok
      change (if sampleOK (a+1) (v+u) then wideScan n (a+1) (w >>> 14) (v+u) else none)=some z at ok
      by_cases hit : sampleOK (a+1) (v+u)=true
      · simp only [hit,ite_true] at ok
        have inc : mertens (a+1)=mertens a+μ (a+1) := sum_Ioc_succ_top (Nat.zero_le _) _
        have curr : v+u=mertens (a+1) := by rw [base,wideMu_sound mu pr h,inc]
        obtain ⟨endpoint,covered⟩ := ih ok curr
        refine ⟨endpoint.trans (congrArg mertens (by omega)),?_⟩
        intro x l upper
        by_cases e : x=a+1
        · subst x
          intro flag
          simpa only [sampleOK,flag,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq,curr] using hit
        · exact covered x (by omega) (by omega)
      · have f : sampleOK (a+1) (v+u)=false := Bool.eq_false_iff.mpr hit
        simp [f] at ok

theorem scan_join {a n m : ℕ} {v z t : ℤ} (l : ScanCert a n v z)
    (r : ScanCert (a+n) m z t) : ScanCert a (n+m) v t := by
  intro mu pr base
  obtain ⟨atMid,one⟩ := l mu pr base
  obtain ⟨last,two⟩ := r mu pr atMid
  refine ⟨(by simpa only [Nat.add_assoc] using last),?_⟩
  intro x lb ub
  by_cases h : x ≤ a+n
  · exact one x lb h
  · exact two x (by omega) (by omega)

theorem reciprocal {q : ℕ} (pos : 0<q) (hi : q ≤ R) : A/(A/q)=q := by
  have qle : q ≤ A/q := (Nat.le_div_iff_mul_le pos).mpr
    ((Nat.mul_self_le_mul_self hi).trans (by decide : R*R ≤ A))
  have vp : 0<A/q := pos.trans_le qle
  have rem := Nat.mod_lt A pos
  have id := Nat.mod_add_div A q
  apply Nat.div_eq_of_lt_le
  · simpa [Nat.mul_comm] using Nat.div_mul_le_self A q
  · rw [Nat.add_mul,one_mul]
    omega

theorem seen_true {q : ℕ} (pos : 0<q) (hi : q ≤ R) (h : Seen (A/q)) : TrueAt q := by
  have reciprocalQ := reciprocal pos hi
  have eq : A/(A/(A/q))=A/q := congrArg (fun k => A/k) reciprocalQ
  simpa only [TrueAt,reciprocalQ] using h eq

end ButheAnchor.Seven.Extended

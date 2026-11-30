import FastNumeric
import WideScan

namespace ButheAnchor.Seven.Extended

private theorem fast_mu (n : ℕ) : ButheNumeric.Fast.mu n=muValue n :=
  (ButheNumeric.Fast.mu_eq n).trans rfl
private theorem fast_large (n : ℕ) : ButheNumeric.Fast.big n=largeValue n :=
  (ButheNumeric.Fast.big_eq n).trans rfl

def readFast (n : ℕ) : Option ℤ :=
  if 0 < n ∧ n ≤ R then some (ButheNumeric.Fast.mu n) else if widePrime n then some (-1) else none
theorem read_fast_eq (n : ℕ) : readFast n=readMu n := by simp only [readFast,readMu,fast_mu]

def hintFast (n w : ℕ) : Option ℤ :=
  if 8192 ≤ w then
    let p := w-8192
    if 1<p ∧ n%(p*p)=0 then some 0 else none
  else
    let a := max 1 w
    let b := n/a
    if n%a=0 ∧ a.gcd b=1 then do
      let x ← readFast a
      let y ← readFast b
      return x*y
    else none
theorem hint_fast_eq (n w : ℕ) : hintFast n w=wideMu n w := by
  simp only [hintFast,wideMu,read_fast_eq]

def fastSample (x : ℕ) (z : ℤ) := !(A/(A/x)==x) || (ButheNumeric.Fast.big (A/x)==z)
theorem sample_fast_eq (x : ℕ) (z : ℤ) : fastSample x z=sampleOK x z := by
  simp only [fastSample,sampleOK,fast_large]

def scanFast : ℕ→ℕ→ℕ→ℤ→Option ℤ
  | 0,_,_,v => some v
  | len+1,a,w,v => do
    let m ← hintFast (a+1) (w%16384)
    let next := v+m
    if fastSample (a+1) next then scanFast len (a+1) (w >>> 14) next else none
theorem scan_fast_eq (n a w : ℕ) (v : ℤ) : scanFast n a w v=wideScan n a w v := by
  induction n generalizing a w v with
  | zero => rfl
  | succ n ih => simp only [scanFast,wideScan,hint_fast_eq,sample_fast_eq,ih]

theorem fast_scan_cert {a n w : ℕ} {v z : ℤ} (ok : scanFast n a w v=some z) : ScanCert a n v z :=
  scan_cert ((scan_fast_eq ..).symm.trans ok)

end ButheAnchor.Seven.Extended

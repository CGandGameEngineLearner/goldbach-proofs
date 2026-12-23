import Conjectures.CenterManuscripts.FujiiCriticalExponent.Bins

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: FiniteRace, Certificate, regenerated integer witnesses
-/


namespace Fujii.FiniteRace

def primeUnit (n : ℕ) : ℕ := if fastPrime n then 1 else 0

def quartet (n d : ℕ) : ℕ := d + primeUnit n - primeUnit (n+2)

private lemma four_steps {n d : ℕ} (hn : n % 4 = 3) (hu : n + 4 ≤ 3000001)
    (he : 0 < quartet n d) :
    Segment n (n+4) d (quartet n d) 1 0 := by
  have a : step n = (primeUnit n : ℤ) := by
    rw [← fastStep_spec (by omega)]
    simp [fastStep, primeUnit, hn, show n % 2 = 1 by omega]
  have b : step (n+1) = 0 := by
    rw [← fastStep_spec (by omega)]
    simp [fastStep, show (n+1) % 2 = 0 by omega]
  have c : step (n+2) = -(primeUnit (n+2) : ℤ) := by
    rw [← fastStep_spec (by omega)]
    simp [fastStep, primeUnit, show (n+2) % 2 = 1 by omega, show (n+2) % 4 = 1 by omega]
    split <;> simp
  have e : step (n+3) = 0 := by
    rw [← fastStep_spec (by omega)]
    simp [fastStep, show (n+3) % 2 = 0 by omega]
  intro h
  have h1 : delta n = (d : ℤ) + primeUnit n := by rw [delta,before_succ,a,h]
  have h2 : delta (n+1) = delta n := by rw [delta,before_succ,b,add_zero]; rfl
  have h3 : delta (n+2) = delta (n+1) - primeUnit (n+2) := by
    rw [delta,before_succ,c,← sub_eq_add_neg]; rfl
  have h4 : delta (n+3) = delta (n+2) := by rw [delta,before_succ,e,add_zero]; rfl
  unfold quartet at he ⊢
  have pos (j : ℕ) (hl : n ≤ j) (hr : j < n+4) : 1 ≤ delta j := by
    have : j = n ∨ j = n+1 ∨ j = n+2 ∨ j = n+3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  refine ⟨?_,pos,?_⟩
  · change delta (n+3) = _
    omega
  · rw [debtBefore_succ,debtBefore_succ,debtBefore_succ,debtBefore_succ]
    omega

def sweep (n d : ℕ) : ℕ → ℕ
  | 0 => d
  | k+1 => let e := quartet n d
           if e == 0 then 0 else sweep (n+4) e k

theorem sweep_ok {n d k e : ℕ} (hn : n % 4 = 3) (hu : n+4*k ≤ 3000001)
    (he : 0 < e) (hs : sweep n d k = e) : Segment n (n+4*k) d e 1 0 := by
  induction k generalizing n d with
  | zero =>
    simp only [sweep] at hs
    subst e
    intro h
    simp [h]
    omega
  | succ k ih =>
    rw [sweep] at hs
    split at hs
    · omega
    rename_i hnz
    have hq := four_steps hn (d := d) (by omega) (by simpa using Nat.pos_of_ne_zero (by simpa using hnz : quartet n d ≠ 0))
    rw [show n+4*(k+1) = n+4+4*k by omega]
    exact segment_join hq (ih (by omega) (by omega) hs)

end Fujii.FiniteRace

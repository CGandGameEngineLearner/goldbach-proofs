import Desk
import Conjectures.Goldbach.TmSevenControlTemplates
import Conjectures.Goldbach.TmSweepExpansion
import Conjectures.Goldbach.TmShiftedTrialCore

/-!
Seven finite controller paths suffice for the three unbounded port families.
The same bit and the same table are used on all paths. The sample endpoints
are allowed to choose either displacement, independently of one another.
-/

namespace Mark18.Shifted
open Conjectures.Goldbach
abbrev Q := Fin 18
abbrev Tape := ℤ → Bool
abbrev Z := Q × ℤ × Tape
abbrev Tm := Q → Bool → Option (Bool × Bool × Q)
abbrev tick (T : Tm) (c : Z) : Option Z := ShiftTrial.step T c
abbrev travel (T : Tm) (c d : Z) := ∃ u, ShiftTrial.run T c u = some d

def p (k x y z : ℕ) := if k = 0 then x+y else if k = 1 then z else x
def q (k x y z : ℕ) := if k = 1 then x+y else z
def head (k x _y z : ℕ) := if k = 0 then x+2 else if k = 1 then z+x+4 else x+z+4

def src (w : Bool) (k : ℕ) (r s i : ℤ) :=
  if k = 0 then decide ((1 ≤ i ∧ i ≤ r) ∨ (r+2 ≤ i ∧ i ≤ r+s+2))
  else if i = r+1 ∨ (k = 2 ∧ i = r+s+3) then w
  else decide ((1 ≤ i ∧ i ≤ r) ∨ (r+3 ≤ i ∧ i ≤ r+s+2))

def dst (k : ℕ) (r s t i : ℤ) :=
  let m := if k = 2 then r+s else r-1
  let n := if k = 2 then 2 else s+1
  decide ((t ≤ i ∧ i ≤ t+m) ∨ (t+m+2 ≤ i ∧ i ≤ t+m+n+2))

def port (w : Bool) (k x y z : ℕ) : Z :=
  (if k = 2 then 14 else 2, head k x y z, src w k (p k x y z) (q k x y z))
def dest (k x y z : ℕ) (t : ℤ) : Z :=
  (14,t,dst k (p k x y z) (q k x y z) t)

-- A may always grow. B may grow only when b is capped. C may grow in
-- either composite branch, and for z=3 in the double-prime branch.
def grows (k x z : ℕ) (t i : ℤ) : Prop :=
  let r : ℤ := p k x x z
  i = (if k = 1 then r+3 else 2) ∨
  (((k = 0 ∧ x = 4) ∨ (k = 1 ∧ x = 3)) ∧
    i = (if k = 1 then r+x+5 else (x:ℤ)+3)) ∨
  ((k ≠ 2 ∨ z = 3) ∧ i = (if k = 1 then t+1 else r+3))

def rep (k x z : ℕ) : Prop :=
  (k = 0 ∧ 2 ≤ x ∧ x ≤ 4 ∧ z = 2) ∨
  (k = 1 ∧ 2 ≤ x ∧ x ≤ 3 ∧ z = 2) ∨
  (k = 2 ∧ x = 2 ∧ 2 ≤ z ∧ z ≤ 3)

def path (T : Tm) (w : Bool) (k x z : ℕ) : Prop :=
  ∃ (t : ℤ) (n : ℕ) (f : ℕ → Z), 0 ≤ t ∧ t ≤ 1 ∧
    f 0 = port w k x x z ∧ f n = dest k x x z t ∧
    (∀ j, j < n → tick T (f j) = some (f (j+1))) ∧
    ∀ j, j < n → grows k x z t (f j).2.1 →
      0 < j ∧ (f (j-1)).2.1 + (f (j+1)).2.1 = 2*(f j).2.1 ∧ (f (j+1)).1 = (f j).1

def Seven (T : Tm) (w : Bool) := ∀ k x z, rep k x z → path T w k x z

def GeneralAt (T : Tm) (w : Bool) (k : ℕ) : Prop :=
  ∀ a b c : ℕ, k ≤ 2 → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    (k < 2 → b ≤ a) → (k = 2 → b = 2) →
    ∃ t, travel T (port w k a b c) (dest k a b c t)

def General (T : Tm) (w : Bool) := ∀ k, GeneralAt T w k

-- Every integer lies in a copy interval. A strict map on ℤ is cofinal
-- and coinitial. This step is needed for equality of the *whole* tape.
theorem covers (φ : ℤ → ℤ) (mono : StrictMono φ) (v : ℤ) :
    ∃ i, φ i ≤ v ∧ v < φ (i+1) := by
  induction v using Int.inductionOn' (b := φ 0) with
  | zero => exact ⟨0,le_rfl,mono (show (0:ℤ) < 0+1 by decide)⟩
  | succ v _ ih =>
    obtain ⟨i,h1,h2⟩ := ih
    by_cases lt : v+1 < φ (i+1)
    · exact ⟨i,by omega,lt⟩
    have hh := mono (show i+1 < i+1+1 by omega)
    exact ⟨i+1,by omega,by omega⟩
  | pred v _ ih =>
    obtain ⟨i,h1,h2⟩ := ih
    by_cases le : φ i ≤ v-1
    · exact ⟨i,le,by omega⟩
    have hh := mono (show i-1 < i by omega)
    exact ⟨i-1,by omega,by rw [show i-1+1 = i by omega]; omega⟩

def cls (k d n : ℕ) :=
  if k = 0 then min d 4 else if k = 1 then min d 3 else min n 3
def sampleX (k b c : ℕ) := if k = 2 then 2 else cls k b c
def sampleZ (k b c : ℕ) := if k = 2 then cls k b c else 2

theorem sample (k b c : ℕ) (hk : k ≤ 2) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    rep k (sampleX k b c) (sampleZ k b c) := by
  have cases' : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases cases' with rfl|rfl|rfl <;> simp [rep,sampleX,sampleZ,cls] <;> omega

theorem expand_one {T : Tm} {w : Bool} (k : ℕ)
    (h : ∀ x z, rep k x z → path T w k x z) : GeneralAt T w k := by
  intro a b c hk ha hb hc hba hb2
  let x := sampleX k b c
  let z := sampleZ k b c
  obtain ⟨t,n,f,ht,ht',first,last,steps,straight⟩ := h x z (sample k b c hk hb hc)
  obtain ⟨φ,⟨mono,fix,fix1,start,start1,copy⟩,width⟩ :=
    (TmSevenControlTemplates w k a b c hk ha hb hc hba hb2).1 t ht ht'
  let W := fun i : ℤ => (φ (i+1) - φ i).toNat
  have w0 : W (f 0).2.1 = 1 := by
    rw [first]
    change (φ ((head k x x z:ℤ)+1) - φ (head k x x z)).toNat = 1
    change φ (head k x x z) = (head k a b c:ℤ) at start
    change φ ((head k x x z:ℤ)+1) = (head k a b c:ℤ)+1 at start1
    rw [start,start1]; omega
  have wn : W (f n).2.1 = 1 := by
    rw [last]
    change (φ (t+1) - φ t).toNat = 1
    rw [fix,fix1]; omega
  have guard (i : ℤ) (wide : 1 < W i) : grows k x z t i := by
    have eq := width i
    let r : ℤ := p k x x z
    change φ (i+1) - φ i =
      1 + (if i = (if k = 1 then r+3 else 2) then ((a-x : ℕ):ℤ) else 0) +
        (if i = (if k = 1 then r+x+5 else (x:ℤ)+3) then ((b-x : ℕ):ℤ) else 0) +
        (if i = (if k = 1 then t+1 else r+3) then ((c-z : ℕ):ℤ) else 0) at eq
    change 1 < (φ (i+1) - φ i).toNat at wide
    have cb : x = b ∨ (k = 0 ∧ x = 4) ∨ (k = 1 ∧ x = 3) := by
      unfold x sampleX cls
      split_ifs <;> omega
    have cc : z = c ∨ k ≠ 2 ∨ z = 3 := by
      unfold z sampleZ cls
      split_ifs <;> omega
    unfold grows
    change i = (if k = 1 then r+3 else 2) ∨
      (((k = 0 ∧ x = 4) ∨ (k = 1 ∧ x = 3)) ∧ i = (if k = 1 then r+x+5 else (x:ℤ)+3)) ∨
      ((k ≠ 2 ∨ z = 3) ∧ i = (if k = 1 then t+1 else r+3))
    by_cases g1 : i = (if k = 1 then r+3 else 2)
    · exact Or.inl g1
    rw [ite_eq_right g1] at eq
    by_cases g2 : i = (if k = 1 then r+x+5 else (x:ℤ)+3)
    · rw [ite_eq_left g2] at eq
      rcases cb with cb|cb
      · rw [show b-x = 0 by omega] at eq
        by_cases g3 : i = (if k = 1 then t+1 else r+3)
        · rw [ite_eq_left g3] at eq
          exact Or.inr (Or.inr ⟨cc.resolve_left (by omega),g3⟩)
        rw [ite_eq_right g3] at eq
        omega
      exact Or.inr (Or.inl ⟨cb,g2⟩)
    rw [ite_eq_right g2] at eq
    by_cases g3 : i = (if k = 1 then t+1 else r+3)
    · rw [ite_eq_left g3] at eq
      exact Or.inr (Or.inr ⟨cc.resolve_left (by omega),g3⟩)
    rw [ite_eq_right g3] at eq
    omega
  have through (j : ℕ) (hj : j < n) (big : 1 < W (f j).2.1) :=
    straight j hj (guard _ big)
  have input : ∀ i v : ℤ, φ i ≤ v → v < φ (i+1) →
      (port w k a b c).2.2 v = (f 0).2.2 i := by
    rw [first]
    exact fun i v hl hu => (copy i v hl hu).1
  obtain ⟨g,output,trace⟩ := TmSweepExpansion 18 T f n φ mono steps w0 wn through
    (port w k a b c).2.2 input n le_rfl
  have tape : g = (dest k a b c t).2.2 := by
    funext v
    obtain ⟨i,hl,hu⟩ := covers φ mono v
    have hv := output i v hl hu
    rw [last] at hv
    exact hv.trans (copy i v hl hu).2.symm
  have s0 : φ (f 0).2.1 = (port w k a b c).2.1 := by rw [first]; exact start
  have sf : (if n = 0 ∨ (f (n-1)).2.1 < (f n).2.1 then φ (f n).2.1
      else φ ((f n).2.1+1)-1) = t := by
    rw [last]
    change (if n = 0 ∨ (f (n-1)).2.1 < t then φ t else φ (t+1)-1) = t
    rw [fix,fix1]
    split <;> omega
  refine ⟨t,∑ j ∈ Finset.range n, W (f j).2.1,?_⟩
  change ShiftTrial.run T ((f 0).1,φ (f 0).2.1,(port w k a b c).2.2) _ =
    some ((f n).1,_,g) at trace
  rw [tape,s0,sf,first,last] at trace
  exact trace

theorem expand {T : Tm} {w : Bool} (h : Seven T w) : General T w :=
  fun k => expand_one k (h k)

end Mark18.Shifted

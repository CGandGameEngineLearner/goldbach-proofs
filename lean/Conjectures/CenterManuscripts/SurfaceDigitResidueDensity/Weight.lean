import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Many

/-!
A shift by the degree of K makes each Vieta update additive in the two untouched weights.
Bounding the largest entry and the largest pair sum gives a factor of at most 55 per eight
letters.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

abbrev Vec := I → ℕ
def update (i : I) (v : Vec) : Vec :=
  fun j => if j = i then v (i+1) + v (i+2) else v j
def wt : Word → Vec → Vec
  | [], x => x
  | i::w, x => update i (wt w x)
lemma wapp (u v : Word) (x : Vec) : wt (u++v) x = wt u (wt v x) := by
  induction u <;> simp [wt, *]
lemma sides (i : I) : i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 ∧
    ∀ j, j ≠ i → j = i+1 ∨ j = i+2 := by revert i;decide
lemma change_self (i : I) (w : Word) (x : Vec) :
    wt (i::w) x i = wt w x (i+1) + wt w x (i+2) := by simp [wt,update]
lemma change_other {i j : I} (w : Word) (x : Vec) (h : j ≠ i) :
    wt (i::w) x j = wt w x j := by simp [wt,update,h]

lemma wt_lin (w : Word) (x y : Vec) (a : ℕ) :
    wt w (fun i => x i + a*y i) = fun i => wt w x i + a * wt w y i := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext j; simp only [wt,ih,update]
    split <;> ring

lemma wt_mono (w : Word) {x y : Vec} (a : ℕ) (h : ∀ i, x i ≤ a*y i) (i : I) :
    wt w x i ≤ a * wt w y i := by
  induction w generalizing i with
  | nil => exact h i
  | cons j w ih =>
    by_cases hh : i = j
    · subst j; rw [change_self,change_self,mul_add];exact Nat.add_le_add (ih _) (ih _)
    rw [change_other w x hh,change_other w y hh];exact ih i

lemma wt_min (w : Word) {x : Vec} {B : ℕ} (h : ∀ i, B ≤ x i) (i : I) :
    B ≤ wt w x i := by
  induction w generalizing i with
  | nil => exact h i
  | cons j w ih =>
    by_cases hh : i = j
    · subst j; rw [change_self];exact (ih _).trans (Nat.le_add_right _ _)
    rw [change_other w x hh];exact ih i

lemma wt_max (w : Word) (x : Vec) (i j : I) :
    wt (i::w) x j ≤ wt (i::w) x i := by
  by_cases h : j = i
  · subst j;exact le_rfl
  rw [change_other w x h, change_self]
  rcases (sides i).2.2.2 j h with rfl|rfl <;> omega

lemma wt_length (w : Word) (x : Vec) (hp : ∀ i, 1 ≤ x i) (i : I)
    (hr : List.IsChain (· ≠ ·) (i::w)) : (i::w).length ≤ wt (i::w) x i := by
  induction w generalizing i with
  | nil => rw [change_self];simp [wt];exact (hp _).trans (Nat.le_add_right _ _)
  | cons j w ih =>
    obtain ⟨hne,hh⟩ := List.isChain_cons.mp hr
    have hb := ih j hh
    rw [change_self,List.length_cons]
    rcases (sides i).2.2.2 j (Ne.symm (hne j rfl)) with rfl|rfl
    · have := wt_min ((i+1)::w) hp (i+2); omega
    · have := wt_min ((i+2)::w) hp (i+1); omega

def Bounds (x : Vec) (a b : ℕ) := (∀ i, x i ≤ a) ∧ ∀ i j, i ≠ j → x i + x j ≤ b
lemma wt_fib (w : Word) {x : Vec} {B : ℕ} (hx : ∀ i, x i ≤ B) :
    Bounds (wt w x) (Nat.fib (w.length+2)*B) (Nat.fib (w.length+3)*B) := by
  induction w with
  | nil =>
    norm_num [Bounds,wt,Nat.fib];exact ⟨hx,fun i j _ => by linarith [hx i,hx j]⟩
  | cons i w ih =>
    let a := Nat.fib (w.length+2)*B
    let b := Nat.fib (w.length+3)*B
    have hab : a ≤ b := Nat.mul_le_mul_right _ (Nat.fib_mono (by omega))
    have h1 (j : I) : wt (i::w) x j ≤ b := by
      apply (wt_max w x i j).trans
      rw [change_self];exact ih.2 _ _ (sides i).2.2.1
    have h2 (j : I) (hj : j ≠ i) : wt (i::w) x j ≤ a := by
      rw [change_other w x hj];exact ih.1 j
    refine ⟨h1,?_⟩
    intro j k hjk
    rw [List.length_cons,show w.length+1+3 = w.length+2+2 by omega,Nat.fib_add_two,add_mul]
    change _ ≤ a + b
    by_cases he : j = i
    · subst j; exact (Nat.add_le_add (h1 i) (h2 k hjk.symm)).trans (Nat.add_comm _ _).le
    exact Nat.add_le_add (h2 j he) (h1 k)

lemma wt_rate (x : Vec) (k : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (w : Word), w.length = 8*n+k → ∀ i, wt w x i ≤ C*55^n := by
  let B := univ.sup x
  refine ⟨Nat.fib (k+2)*B,?_⟩
  intro n
  induction n with
  | zero =>
    intro w hw i
    simp at hw
    simpa [hw] using (wt_fib w (B:=B) (fun i => le_sup (f:=x) (mem_univ i))).1 i
  | succ n ih =>
    intro w hw i
    have h := wt_fib (w.take 8) (ih (w.drop 8) (by simp;omega))
    have hl : (w.take 8).length = 8 := by simp;omega
    rw [← List.take_append_drop 8 w,wapp,pow_succ, ← mul_assoc,mul_comm _ 55]
    rw [hl] at h
    exact h.1 i

end
end SDR

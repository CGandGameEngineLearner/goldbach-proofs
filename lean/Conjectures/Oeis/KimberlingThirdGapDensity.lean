import Mathlib
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts0
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts1
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts2
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts3
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts4
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts5
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts6
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts7
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts8
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts9
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts10
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts11
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts12
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts13
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts14
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts15
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts16
import Conjectures.Oeis.KimberlingThirdGapDensity.Cuts17
import Conjectures.Oeis.KimberlingThirdGapDensity.Premises

namespace Kimberling.GapCertificate
open Deduced Patterns

theorem contradiction {v : ℕ → Prop} (hp : Valid v premise) : False := by
  have h0 := piece0 hp first
  have h1 := piece1 hp h0
  have h2 := piece2 hp h1
  have h3 := piece3 hp h2
  have h4 := piece4 hp h3
  have h5 := piece5 hp h4
  have h6 := piece6 hp h5
  have h7 := piece7 hp h6
  have h8 := piece8 hp h7
  have h9 := piece9 hp h8
  have h10 := piece10 hp h9
  have h11 := piece11 hp h10
  have h12 := piece12 hp h11
  have h13 := piece13 hp h12
  have h14 := piece14 hp h13
  have h15 := piece15 hp h14
  have h16 := piece16 hp h15
  have h17 := piece17 hp h16
  have h18 := piece18 hp h17
  have h19 := piece19 hp h18
  have h20 := piece20 hp h19
  have h21 := piece21 hp h20
  have h22 := piece22 hp h21
  have h23 := piece23 hp h22
  have h24 := piece24 hp h23
  have h25 := piece25 hp h24
  have h26 := piece26 hp h25
  have h27 := piece27 hp h26
  have h28 := piece28 hp h27
  have h29 := piece29 hp h28
  have h30 := piece30 hp h29
  have h31 := piece31 hp h30
  have h32 := piece32 hp h31
  have h33 := piece33 hp h32
  have h34 := piece34 hp h33
  have h35 := piece35 hp h34
  have h36 := piece36 hp h35
  have h37 := piece37 hp h36
  have h38 := piece38 hp h37
  have h39 := piece39 hp h38
  have h40 := piece40 hp h39
  have h41 := piece41 hp h40
  have h42 := piece42 hp h41
  have h43 := piece43 hp h42
  have h44 := piece44 hp h43
  have h45 := piece45 hp h44
  have h46 := piece46 hp h45
  have h47 := piece47 hp h46
  have h48 := piece48 hp h47
  have h49 := piece49 hp h48
  have h50 := piece50 hp h49
  have h51 := piece51 hp h50
  have h52 := piece52 hp h51
  exact impossible h52 9693 (by decide) (by decide +kernel)

end Kimberling.GapCertificate

namespace Kimberling
open Deduced Patterns

/-- The eight positions next to the input, and its two distant images. -/
def branch (p : Spot) (j : ℕ) : Spot :=
  if usable p then
    if j < 8 then (p.1, p.2+j-1)
    else if j = 8 then scale p 2 0
    else scale p 3 2
  else (1,1)

theorem branch_pos (p : Spot) (j : ℕ) : 1 ≤ (branch p j).1 := by
  unfold branch
  split
  · rename_i h
    have := h.1
    split
    · exact this
    split <;> simp only [scale] <;> omega
  · exact le_rfl

theorem is_clear {p : Spot} {n : ℕ} {c : ℕ → ℕ} (h : usable p)
    (hmiss : ∀ j : Fin 10, ¬ Close c (coord n (branch p j))) : Clear c (coord n p) := by
  have := h.2
  refine ⟨by unfold coord; omega,?_,?_,?_⟩
  · intro x hx hx'
    have hh := hmiss ⟨x+1-coord n p,by omega⟩
    simp only [branch, h,ite_true,ite_eq_left (show x+1-coord n p < 8 by omega)] at hh
    have he : coord n (p.1, p.2+(x+1-coord n p)-1) = x := by
      simp only [coord] at hx hx' ⊢
      omega
    rwa [he] at hh
  · have hh := hmiss 8
    simpa [branch,h,scaled] using hh
  · have hh := hmiss 9
    simpa [branch,h,scaled] using hh

namespace GapCertificate

abbrev Seeds := Fin 4096 × Fin 10

def family (r : Seeds) := branch (location spatial r.1) r.2

theorem cover {a b c : ℕ → ℕ} (S : Triple a b c) (n : ℕ) :
    ∃ r : Seeds, Close c (coord n (family r)) := by
  by_contra! h
  have P : Prereq (location spatial) n c := by
    intro i hi u
    exact is_clear u fun j => h (⟨i,hi⟩,j)
  exact contradiction (founded S P (rule cards))

theorem frequency {a b c : ℕ → ℕ} (S : Triple a b c) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, n ≤ ((Finset.range (K*n)).filter
      (fun i => c (i+1) = c i+2)).card := by
  apply affine_count family (fun i => branch_pos _ _) c S.cindex
  intro x
  obtain ⟨r,hr⟩ := cover S x
  exact ⟨r, S.consecutive hr⟩

end GapCertificate
end Kimberling

theorem Conjectures.Oeis.KimberlingThirdGapDensity : (by
  exact (∀ a b c : ℕ → ℕ,
    a 0 = 1 → b 0 = 2 → c 0 = 3 →
    (∀ n : ℕ,
      let used (x : ℕ) : Prop := ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i;
      IsLeast {k : ℕ | 2 * b n ≤ k ∧ ¬ used k} (a (n + 1)) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ¬ used k ∧ k ≠ a (n + 1)} (b (n + 1)) ∧
      c (n + 1) = a (n + 1) + b (n + 1)) →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
      m ≤ ((Finset.range (K * m)).filter (fun i => c (i + 1) = c i + 2)).card)) := by
  intro a b c ha hb hc h
  exact Kimberling.GapCertificate.frequency (a:=a) (b:=b)
    ⟨ha,hb,hc,fun n => (h n).1,fun n => (h n).2.1,fun n => (h n).2.2⟩

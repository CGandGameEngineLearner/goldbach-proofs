import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxMoves
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxScaledSigns

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

variable {b e : ℕ} {t : ℤ} {a u v w : Word} {i j : I} {n : ℕ} {p : Pt}

/- Correct an arbitrary orbit word under a prescribed initial segment, as in
SurfaceDigitResidueDensity.Dense.propagate. -/
lemma restore (L : Tests) (B : ℕ) (ha : Reduced a) (hp : S.link (S.T b e t) e w p) :
    ∃ v q, Reduced (a++v) ∧ Tall B v ∧ v.length ≤ span B (S.group b e t L) ∧
      S.link (S.T b e t) e (a++v) q ∧ ∀ i, p i ≡ q i [ZMOD modulus L] := by
  let M := S.group b e t L
  let F := env S.D (S.T b e t)
  have : NeZero M := ⟨(S.group_pos _ _ _ _).ne'⟩
  obtain ⟨v,_,hr,ht,_,hl,_,he⟩ := correct (M:=M) F a (a.reverse++w) [] ha B
  have hm : modPt M (F.v (a++v)) = modPt M (F.v w) := by
    rw [F.mod_app,he,← F.mod_app,F.app,F.app]
    exact congrArg (modPt M) (act_act_reverse F.K F.a F.b F.c a (F.v w))
  obtain ⟨q,hq,hc⟩ := S.move (v:=a++v) hp hm
  exact ⟨v,q,hr,ht,by simpa using hl,hq,hc⟩

lemma adjust {α : Type} {P : ℕ} (f : ℕ → α) (hp : 1 ≤ P) (hf : ∀ n, f (n+P) = f n) (n k : ℕ) :
    ∃ r, k ≤ r ∧ r ≤ k + P ∧ f r = f n := by
  have h (x m : ℕ) : f (x+P*m) = f x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,hf,ih]
  let z := n+P*k
  have hz : k ≤ z := le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_left _ _)
  refine ⟨k+(z-k) % P,Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mod_lt _ hp).le _,?_⟩
  rw [← h (k+(z-k) % P) ((z-k)/P),Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hz]
  exact h n k

lemma resize (L : Tests) (k : ℕ)
    (hp : S.link (S.T b e t) e (tailWord a i j n u) p) :
    ∃ r q, k ≤ r ∧ r ≤ k + (S.group b e t L)^3 ∧
      S.link (S.T b e t) e (tailWord a i j r u) q ∧ ∀ i, p i ≡ q i [ZMOD modulus L] := by
  let M := S.group b e t L
  let F := env S.D (S.T b e t)
  have : NeZero M := ⟨(S.group_pos _ _ _ _).ne'⟩
  obtain ⟨P,hP,hb,hf⟩ := tail_period (M:=M) F a u i j
  obtain ⟨r,hr,hr',hm⟩ := adjust (fun r => modPt M (F.v (tailWord a i j r u))) hP hf n k
  obtain ⟨q,hq,hc⟩ := S.move (v:=tailWord a i j r u) hp hm
  exact ⟨r,q,hr,hr'.trans (Nat.add_le_add_left hb _),hq,hc⟩

lemma congr_extend {x y M : ℤ} {p q : Pt} (h : x ≡ y [ZMOD M]) (hq : ∀ i, p i ≡ q i [ZMOD M]) :
    ∀ i, extend x p i ≡ extend y q i [ZMOD M] := by
  intro i; fin_cases i
  · exact h
  · exact hq 0
  · exact hq 1
  · exact hq 2

end Sys

end
end SFD

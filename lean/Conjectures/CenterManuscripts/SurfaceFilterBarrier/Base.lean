import Mathlib
import Conjectures.CenterManuscripts.SurfaceGrowthGap.SolWords
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Final

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength
abbrev I := Fin 3
abbrev Pt := Fin 3 → ℤ
abbrev Word := List I

structure E where
  K : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  s : Pt

namespace E
def turn (F : E) := act F.K F.a F.b F.c
def v (F : E) (w : Word) := F.turn w F.s
def k (F : E) := Ks F.K F.a F.b F.c F.s
def Good (F : E) := GrowthHyp F.K F.a F.b F.c F.s ∧ ∀ j, F.s j < F.k
def Fit (F : E) (t : ℤ) (J : ℕ) := F.Good ∧ 2 ≤ t ∧ t ≤ F.k ∧ 2*F.K ≤ t^J
variable {F : E} {t : ℤ} {J : ℕ} {w u : Word} {i j l : I}
lemma Good.kbig (h : F.Good) : 6 < F.k := by
  unfold k Ks
  linarith [h.1.big]
lemma Good.Kbig (h : F.Good) : 6 < F.K := by
  linarith [h.1.big,h.1.pos 0,h.1.pos 1,h.1.pos 2,abs_nonneg F.a,abs_nonneg F.b,abs_nonneg F.c]
lemma Good.inv (h : F.Good) (hw : Reduced w) : Inv F.k w (F.v w) :=
  forward_growth _ _ _ _ _ h.1 _ hw
lemma Good.inj (h : F.Good) (hw : Reduced w) (hu : Reduced u) (he : F.v w = F.v u) : w = u :=
  SurfaceGrowthGap.act_injective h.1 h.2 hw hu he
lemma other (F : E) (w : Word) (h : j ≠ i) : F.v (i::w) j = F.v w j := vieta_ne _ _ _ _ _ _ h _
lemma prod (p : Pt) (h1 : i ≠ j) (h2 : i ≠ l) (h3 : j ≠ l) : oth p i = p j * p l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [oth] at h1 h2 h3 ⊢ <;> exact mul_comm _ _
lemma Good.bounds (h : F.Good) (hw : Reduced (i::w)) :
    F.k * oth (F.v w) i ≤ F.v (i::w) i ∧
    F.v (i::w) i ≤ 2 * F.K * oth (F.v w) i := by
  have hp := (h.inv (SurfaceCore.reduced_tail hw)).1
  have hm := ((h.inv hw).2 i w rfl).2.1
  change F.k * oth (vieta F.K F.a F.b F.c i (F.v w)) i ≤ _ at hm
  rw [oth_vieta] at hm
  refine ⟨hm,?_⟩
  change vieta _ _ _ _ _ (F.v w) i ≤ _
  rw [vieta_self]
  have hl := lin_abs_le F.a F.b F.c i
  have hk := h.Kbig
  have ho := oth_ge_one _ hp i
  nlinarith [hp i, le_abs_self (SurfaceDigitLength.lin F.a F.b F.c i),
    h.1.big,h.1.pos 0,h.1.pos 1,h.1.pos 2]
lemma Good.advance (h : F.Good) (hw : Reduced (i::w)) : F.v w i < F.v (i::w) i := by
  cases w with
  | nil => exact (h.2 i).trans_le (by simpa using ((h.inv hw).2 i [] rfl).2.2)
  | cons j u =>
    have hn : i ≠ j := by simpa using hw 0 (by simp)
    exact (((h.inv (SurfaceCore.reduced_tail hw)).2 j u rfl).1 i hn).trans
      (by rw [← other F (j::u) hn.symm]; exact ((h.inv hw).2 i _ rfl).1 j hn.symm)

end E

def Tall (B : ℕ) (w : Word) := ∀ i : I, ∃ a b : Word, w = a ++ i::b ∧ B ≤ b.length

lemma tail_red {u w : Word} (h : Reduced (u++w)) : Reduced w := by
  induction u with
  | nil => exact h
  | cons i u ih => exact ih (SurfaceCore.reduced_tail h)

lemma Tall.pre {B : ℕ} {w : Word} (hw : Tall B w) (u : Word) : Tall B (u++w) := by
  intro i
  obtain ⟨a,b,e,hle⟩ := hw i
  exact ⟨u++a,b,by rw [e,List.append_assoc],hle⟩

lemma Tall.big {F : E} {t : ℤ} {J B : ℕ} {w : Word}
    (h : F.Fit t J) (hw : Reduced w) (ht : Tall B w) (i : I) :
    t^B < F.v w i := by
  obtain ⟨a,b,rfl,hle⟩ := ht i
  clear ht
  induction a with
  | nil =>
    apply lt_of_lt_of_le _ (((h.1.inv hw).2 i b rfl).2.2)
    have h1 := h.2.1
    exact (pow_lt_pow_right₀ (by linarith : 1 < t) (show B < (i::b).length by simp;omega)).trans_le
      (pow_le_pow_left₀ (by linarith) h.2.2.1 _)
  | cons j a ih =>
    have hi := ih (SurfaceCore.reduced_tail hw)
    rw [List.cons_append]
    by_cases he : i = j
    · subst j; exact hi.trans (h.1.advance hw)
    rw [E.other F _ he]; exact hi

def env (D : Data) (T : ℤ) : E :=
  ⟨D.K.eval T,D.a.eval T,D.b.eval T,D.c.eval T,seedAt D T⟩

end
end SFB

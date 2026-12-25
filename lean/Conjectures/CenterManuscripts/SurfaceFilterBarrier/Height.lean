import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Read
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Pairs

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap
def Exp (B : ℕ) (f : Pt → ℤ) :=
  ∃ c : ℕ, ∀ (n : ℕ), 0 < n → ∀ p : Pt, (∀ i, (p i).natAbs ≤ B^n) → (f p).natAbs ≤ c^n
variable {B : ℕ} {f g : Pt → ℤ}

lemma Exp.const (B : ℕ) (a : ℤ) : Exp B (fun _ => a) := by
  refine ⟨a.natAbs+1,fun n hn p _ => ?_⟩
  exact le_trans (Nat.le_succ _) (le_self_pow₀ (by omega) hn.ne')
lemma Exp.add (hf : Exp B f) (hg : Exp B g) : Exp B (fun p => f p + g p) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨(c+d)*2,fun n hn p h => ?_⟩
  rw [mul_pow]
  refine (Int.natAbs_add_le _ _).trans ?_
  have h1 := (hc n hn p h).trans (Nat.pow_le_pow_left (Nat.le_add_right c d) n)
  have h2 := (hd n hn p h).trans (Nat.pow_le_pow_left (Nat.le_add_left d c) n)
  have h3 : 2 ≤ 2^n := le_self_pow₀ (by decide) hn.ne'
  exact le_trans (by omega) (Nat.mul_le_mul_left _ h3)
lemma Exp.sub (hf : Exp B f) (hg : Exp B g) : Exp B (fun p => f p - g p) := by
  simp only [sub_eq_add_neg]
  apply hf.add
  simpa [Exp] using hg
lemma Exp.mul (hf : Exp B f) (hg : Exp B g) : Exp B (fun p => f p * g p) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨c*d,fun n hn p h => ?_⟩
  rw [mul_pow,Int.natAbs_mul]
  exact Nat.mul_le_mul (hc n hn p h) (hd n hn p h)
lemma Exp.div (hf : Exp B f) (a : ℤ) : Exp B (fun p => f p / a) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨c,fun n hn p h => (Int.natAbs_ediv_le_natAbs _ _).trans (hc n hn p h)⟩

lemma Exp.turn (B : ℕ) (F : E) (c : Word) (i : I) : Exp B (fun p => F.turn c p i) := by
  induction c generalizing i with
  | nil => exact ⟨B,fun _ _ _ h => h i⟩
  | cons j w ih =>
    change Exp B (fun p => vieta _ _ _ _ _ (F.turn w p) i)
    by_cases he : i=j
    · subst j
      simp only [vieta_self]
      have ht : Exp B (fun p => oth (F.turn w p) i) := by
        fin_cases i
        · exact (ih 1).mul (ih 2)
        · exact (ih 0).mul (ih 2)
        · exact (ih 0).mul (ih 1)
      exact (((Exp.const _ _).mul ht).add (Exp.const _ _)).sub (ih i)
    simp only [vieta_ne _ _ _ _ _ _ he]; exact ih i

lemma Exp.read (B : ℕ) {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (c : Word) (i : I) :
    Exp B (fun p => fromOrbit X T e ((env D T).turn c p) i) := by
  have ht := Exp.turn B (env D T) c
  have hx := ((ht 0).sub (Exp.const B (D.α.eval T))).div (D.cX.eval T)
  have hy := ((ht 1).sub (Exp.const B (D.β.eval T))).div (D.cY.eval T)
  have ha := ((Exp.const B (X.W0.eval T + X.We.eval T * e)).add
    ((Exp.const B (X.Wx.eval T)).mul hx)).add ((Exp.const B (X.Wy.eval T)).mul hy)
  fin_cases i
  · exact hx
  · exact hy
  · exact ((((Exp.const _ _).mul (ht 2)).sub ha).div _).add
      ((Exp.const _ _).mul (((Exp.const _ _).add hx).add hy))

abbrev Cuts (k : ℕ) := {w : Word // w.length ≤ k}
instance instCuts (k : ℕ) : Finite (Cuts k) := List.finite_length_le I k

lemma read_bound (B : ℕ) {D : Data} (X : Aux D) (T : ℤ) (e k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ p : Pt, (∀ i, (p i).natAbs ≤ B^n) →
      ∀ c : Cuts k, ∀ i, (fromOrbit X T e ((env D T).turn c p) i).natAbs ≤ C^n := by
  classical
  let := Fintype.ofFinite (Cuts k)
  choose b hb using fun j : Cuts k × I => Exp.read B X T e j.1.val j.2
  refine ⟨2 + Finset.univ.sup b,by omega,fun n hn p hp c i =>
    (hb (c,i) n hn p hp).trans (Nat.pow_le_pow_left ?_ _)⟩
  exact (Finset.le_sup (f:=b) (Finset.mem_univ (c,i))).trans (Nat.le_add_left _ _)

lemma exp_big (F : E) (h : F.Good) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ w : Word, Reduced w → ∀ i, (F.v w i).natAbs ≤ b^(expVec w i+1) := by
  let b := 2*F.K*(F.s 0+F.s 1+F.s 2)
  have hk : 1 ≤ 2*F.K := by linarith [h.Kbig]
  have h0 := h.1.pos 0
  have h1 := h.1.pos 1
  have h2 := h.1.pos 2
  have hb : 1 ≤ b := by unfold b; nlinarith
  refine ⟨b.toNat,by omega,fun w hw i => ?_⟩
  have aux (v : Word) (hr : Reduced v) (r : I) :
      2*F.K*F.v v r ≤ b^(expVec v r+1) := by
    induction v generalizing r with
    | nil =>
      change 2*F.K*F.s r ≤ b^(0+1)
      rw [pow_one]; unfold b;apply mul_le_mul_of_nonneg_left _ (by omega)
      fin_cases r
      · change F.s 0 ≤ _;omega
      · change F.s 1 ≤ _;omega
      · change F.s 2 ≤ _;omega
    | cons i w ih =>
      by_cases he : r=i
      · subst r
        obtain ⟨j,l,hij,hil,hjl⟩ := (by decide : ∀ i : I, ∃ j l : I, i ≠ j ∧ i ≠ l ∧ j ≠ l) i
        rw [exp_pair hij hil hjl,pow_add]
        have hr' := SurfaceCore.reduced_tail hr
        have hp := (h.inv hr').1
        have hu := (h.bounds hr).2
        rw [E.prod _ hij hil hjl] at hu
        apply le_trans (mul_le_mul_of_nonneg_left hu (by omega : 0 ≤ 2*F.K))
        rw [show 2*F.K*(2*F.K*(F.v w j*F.v w l)) = (2*F.K*F.v w j)*(2*F.K*F.v w l) by ring]
        exact mul_le_mul (ih hr' j) (ih hr' l)
          (mul_nonneg (by omega) (by linarith [hp l])) (pow_nonneg (by omega) _)
      rw [E.other F _ he,expVec_cons_ne _ _ he]
      exact ih (SurfaceCore.reduced_tail hr) r
  have hp := (h.inv hw).1 i
  have he := (le_mul_of_one_le_left (by linarith : 0 ≤ F.v w i) hk).trans (aux w hw i)
  rw [← Nat.cast_le (α:=ℤ)]
  rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega),Int.natCast_natAbs,abs_of_pos (by omega : 0 < F.v w i)]
  exact he

end
end SFB

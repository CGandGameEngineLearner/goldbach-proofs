import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Base

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength

def Apart (r s x y u v : ℤ) := (x*r < y ∧ u*s < v) ∨ (y*r < x ∧ v*s < u)
lemma Apart.flip {r s x y u v : ℤ} (h : Apart r s x y u v) : Apart r s y x v u := Or.symm h

variable {F G : E} {t z : ℤ} {u w v : Word} {i j l : I} {J B g n a b : ℕ}

lemma smaller (hx : 2 ≤ t) (hy : 1 ≤ z) (h : a ≤ b) (h1 : 1 ≤ a)
    {x y : ℤ} (h2 : t^g < y) (h3 : z*y ≤ x) :
    z^a * t^g < x^b := by
  have ht : 1 ≤ t^g := one_le_pow₀ (by linarith)
  have hy' : 1 ≤ y := by linarith
  have hz : 1 ≤ z*y := one_le_mul_of_one_le_of_one_le hy hy'
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by linarith : 0 ≤ z*y) h3 b)
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ hz h)
  rw [mul_pow]
  exact mul_lt_mul_of_pos_left (h2.trans_le (le_self_pow₀ hy' (by omega))) (by positivity)

lemma rec_lt {x y q : ℤ} (ht : 2 ≤ t) (hy : 1 ≤ y) (hx0 : 1 ≤ x)
    (ha : a ≤ b) (hx : x ≤ t^J * (y*q))
    (h : q^a * t^(g+J*a) < y^(b-a)) : x^a * t^g < y^b := by
  have ht' : 0 < t := by linarith
  have hy' : 0 < y := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hx a)
    (by positivity : 0 ≤ t^g))
  have hh := mul_lt_mul_of_pos_left h (pow_pos hy' a)
  rw [← pow_add, Nat.add_sub_of_le ha] at hh
  rw [mul_pow,mul_pow,← pow_mul]
  rw [pow_add] at hh
  linarith only [hh]

lemma rec_gt {x y q : ℤ} (ht : 2 ≤ t) (hy : 1 ≤ y)
    (ha : a ≤ b) (hx : y*q ≤ x) (hq : 1 ≤ q)
    (h : y^(b-a) * t^(g+J*a) < q^a) : y^b * t^g < x^a := by
  have ht' : 1 ≤ t := by linarith
  have hy' : 0 < y := by linarith
  have hh := mul_lt_mul_of_pos_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (Nat.le_add_right g (J*a)))
      (by positivity : 0 ≤ y^(b-a))).trans_lt h) (pow_pos hy' a)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha, ← mul_pow] at hh
  exact hh.trans_le (pow_le_pow_left₀ (by positivity) hx a)

lemma E.Fit.product (h : F.Fit t J) (hw : Reduced (i::w))
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    F.v w j * F.v w l ≤ F.v (i::w) i ∧
    F.v (i::w) i ≤ t^J * (F.v w j * F.v w l) := by
  have hp := h.1.bounds hw
  have ho := oth_ge_one _ (h.1.inv (SurfaceCore.reduced_tail hw)).1 i
  rw [E.prod _ hij hil hjl] at hp ho
  exact ⟨(le_mul_of_one_le_left (by linarith) (by linarith [h.1.kbig])).trans hp.1,
    hp.2.trans (mul_le_mul_of_nonneg_right h.2.2.2 (by linarith))⟩

def Compare (F G : E) (t z : ℤ) (w v : Word) (J B n : ℕ) :=
  ∀ (u : Word) (i j l : I) (a b g : ℕ), i ≠ j → i ≠ l → j ≠ l →
    a+b ≤ n → 0 < a+b → n ≤ u.length → g+n*n*J ≤ B →
    Reduced (l::(u++w)) → Reduced (l::(u++v)) →
    Apart (t^g) (z^g) (F.v (u++w) i ^ a) (F.v (u++w) j ^ b)
      (G.v (u++v) i ^ a) (G.v (u++v) j ^ b)

lemma end_gap (h : F.Fit t J) (hw : Reduced w) (ht : Tall B w) (hg : g ≤ B) (i : I) :
    t^g < F.v w i :=
  (pow_le_pow_right₀ (by linarith [h.2.1]) hg).trans_lt (ht.big h hw i)

set_option maxHeartbeats 900000 in
lemma compare_head (h : F.Fit t J) (h' : G.Fit z J) (hw : Tall B w) (hv : Tall B v)
    (ih : Compare F G t z w v J B n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hn : a+b ≤ n+1) (ha : 0 < a) (hu : n ≤ u.length)
    (hg : g+(n+1)*(n+1)*J ≤ B)
    (hr : Reduced (i::(u++w))) (hr' : Reduced (i::(u++v))) :
    Apart (t^g) (z^g) (F.v (i::(u++w)) i ^ a) (F.v (i::(u++w)) j ^ b)
      (G.v (i::(u++v)) i ^ a) (G.v (i::(u++v)) j ^ b) := by
  rw [E.other _ _ hij.symm, E.other _ _ hij.symm]
  have hp := (h.1.inv (SurfaceCore.reduced_tail hr)).1
  have hp' := (h'.1.inv (SurfaceCore.reduced_tail hr')).1
  have h1 := h.product hr hij hil hjl
  have h2 := h'.product hr' hij hil hjl
  by_cases hab : b ≤ a
  · have aux {A : E} {r : ℤ} {p : Word} (hf : A.Fit r J) (ht : Tall B p)
        (hs : Reduced (i::(u++p))) : A.v (u++p) j ^ b * r^g < A.v (i::(u++p)) i ^ a := by
      have hq := SurfaceCore.reduced_tail hs
      have hj := (hf.1.inv hq).1 j
      have hl := end_gap hf hq (ht.pre u) (by omega : g ≤ B) l
      have hx := (hf.product hs hij hil hjl).1
      rcases Nat.eq_zero_or_pos b with he|hb
      · rw [he,pow_zero,one_mul]
        have ht1 : 1 ≤ r^g := one_le_pow₀ (by linarith [hf.2.1])
        have hl' := hl.trans_le ((le_mul_of_one_le_left (by linarith) hj).trans hx)
        exact hl'.trans_le (le_self_pow₀ (ht1.trans hl'.le) ha.ne')
      exact smaller hf.2.1 hj hab hb hl hx
    exact Or.inr ⟨aux h hw hr,aux h' hv hr'⟩
  have hle : g+J*a+n*n*J ≤ B := by
    have := Nat.mul_le_mul_right J (show a ≤ n+1 by omega)
    nlinarith
  have hi := ih u l j i a (b-a) (g+J*a) hjl.symm hil.symm hij.symm (by omega)
    (by omega) hu hle hr hr'
  rcases hi with ⟨a1,a2⟩|⟨a1,a2⟩
  · exact Or.inl ⟨rec_lt h.2.1 (hp j) ((h.1.inv hr).1 i) (by omega) h1.2 a1,
      rec_lt h'.2.1 (hp' j) ((h'.1.inv hr').1 i) (by omega) h2.2 a2⟩
  · exact Or.inr ⟨rec_gt h.2.1 (hp j) (by omega) h1.1 (hp l) a1,
      rec_gt h'.2.1 (hp' j) (by omega) h2.1 (hp' l) a2⟩

lemma E.Fit.compare (h : F.Fit t J) (h' : G.Fit z J) (hw : Tall B w) (hv : Tall B v) (n : ℕ) :
    Compare F G t z w v J B n := by
  induction n with
  | zero => intro u i j l a b g _ _ _ ha hb; omega
  | succ n ih =>
    intro u i j l a b g hij hil hjl hn hab hu hg hr hr'
    have gap {A : E} {r : ℤ} {p : Word} (hf : A.Fit r J) (ht : Tall B p)
        (hs : Reduced (l::(u++p))) (m : I) (d : ℕ) (hd : 0 < d) : 1*r^g < A.v (u++p) m ^ d := by
      rw [one_mul]
      have hq := SurfaceCore.reduced_tail hs
      exact (end_gap hf hq (ht.pre u) (by omega : g ≤ B) m).trans_le
        (le_self_pow₀ ((hf.1.inv hq).1 m) hd.ne')
    by_cases ha : a=0
    · rw [ha,pow_zero,pow_zero]
      exact Or.inl ⟨gap h hw hr j b (by omega),gap h' hv hr' j b (by omega)⟩
    by_cases hb : b=0
    · rw [hb,pow_zero,pow_zero]
      exact Or.inr ⟨gap h hw hr i a (by omega),gap h' hv hr' i a (by omega)⟩
    cases u with
    | nil => simp at hu
    | cons m u =>
      have hne : l ≠ m := by simpa using hr 0 (by simp)
      have hm : m=i ∨ m=j := (by decide : ∀ i j l m : Fin 3, i ≠ j → i ≠ l → j ≠ l → l ≠ m → m=i ∨ m=j) i j l m hij hil hjl hne
      simp only [List.length_cons] at hu
      rcases hm with rfl|rfl
      · exact compare_head h h' hw hv ih hij hil hjl hn (by omega) (by omega) hg
          (SurfaceCore.reduced_tail hr) (SurfaceCore.reduced_tail hr')
      · exact (compare_head (a := b) (b := a) h h' hw hv ih hij.symm hjl hil (by omega)
          (by omega) (by omega) hg (SurfaceCore.reduced_tail hr) (SurfaceCore.reduced_tail hr')).flip

end
end SFB

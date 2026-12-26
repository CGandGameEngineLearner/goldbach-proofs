import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ApproxSample

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

namespace Approx
open Filter Topology Polynomial

variable {D A : Type} [NormedField D] [CommRing A] [IsDomain A]
    {s : Sample A D} {f g a b r t : ℕ → D} {x y i j v w : D}

structure Fixed (s : Sample A D) (W : Affine D) : Prop where
  h₁ : s.Near (fun _ => W.a₁) W.a₁
  h₂ : s.Near (fun _ => W.a₂) W.a₂
  h₃ : s.Near (fun _ => W.a₃) W.a₃
  h₄ : s.Near (fun _ => W.a₄) W.a₄
  h₆ : s.Near (fun _ => W.a₆) W.a₆

variable {W : Affine D}
namespace Sample.Near
lemma ne (hf : s.Near f x) (hg : s.Near g y) (he : x ≠ y) :
    ∀ᶠ n in u, f n ≠ g n :=
  ((hf.sub hg).nonzero (sub_ne_zero.mpr he)).mono fun _ h => sub_ne_zero.mp h

omit [IsDomain A] in
lemma neg (hf : s.Near f x) : s.Near (fun n => -(f n)) (-x) := by
  let _ := s.into.toAlgebra
  exact ⟨IsAlgebraic.neg (R:=A) (a:=(f:Germ u D)) hf.1,hf.2.neg⟩

lemma sq (hf : s.Near f x) : s.Near (fun n => f n ^ 2) (x^2) := by
  simp only [pow_two]
  exact hf.mul hf

lemma cube (hf : s.Near f x) : s.Near (fun n => f n ^ 3) (x^3) := by
  simp only [show 3 = 2+1 from rfl,pow_succ _ 2]
  exact hf.sq.mul hf

lemma divide (hf : s.Near f x) (hg : s.Near g y) :
    s.Near (fun n => f n / g n) (x/y) := by
  by_cases e : y = 0
  · subst y
    have hh := hf.sub hf
    simp only [sub_self] at hh
    rw [div_zero]
    exact hh.replace (hg.zero.mono fun n hn => by simp [hn])
  exact hf.div hg e

lemma eqns (hf : s.Near f x) (hg : s.Near g y) (hi : Fixed s W)
    [W.IsElliptic] (hp : W.Nonsingular x y) :
    ∀ᶠ n in u, W.Nonsingular (f n) (g n) := by
  have h₁ := (hg.sq.add ((hi.h₁.mul hf).mul hg)).add (hi.h₃.mul hg)
  have h₂ := ((hf.cube.add (hi.h₂.mul hf.sq)).add (hi.h₄.mul hf)).add hi.h₆
  have e := (Affine.equation_iff x y).mp (Affine.equation_iff_nonsingular.mpr hp)
  rw [e] at h₁
  exact (h₁.equ h₂).mono fun n hn => Affine.equation_iff_nonsingular.mp
    ((Affine.equation_iff _ _).mpr hn)

lemma negY (hf : s.Near f x) (hg : s.Near g y) (hi : Fixed s W) :
    s.Near (fun n => W.negY (f n) (g n)) (W.negY x y) :=
  (hg.neg.sub (hi.h₁.mul hf)).sub hi.h₃

end Sample.Near

lemma eventually_sum (hi : Fixed s W)
    (hf : s.Near f x) (hg : s.Near g y) (ha : s.Near a i) (hb : s.Near b j)
    (hr : s.Near r v) (ht : s.Near t w)
    {p : W.Nonsingular x y} {q : W.Nonsingular i j} {o : W.Nonsingular v w}
    (he : Affine.Point.some x y p + Affine.Point.some i j q = Affine.Point.some v w o) :
    ∀ᶠ n in u, ∀ (p' : W.Nonsingular (f n) (g n)) (q' : W.Nonsingular (a n) (b n))
       (o' : W.Nonsingular (r n) (t n)),
      Affine.Point.some _ _ p' + Affine.Point.some _ _ q' = Affine.Point.some _ _ o' := by
  have hne : ¬ (x = i ∧ y = W.negY i j) := by
    rintro ⟨e,e'⟩
    rw [Affine.Point.add_of_Y_eq e e'] at he
    cases he
  have hn : ∀ᶠ n in u, ¬(f n = a n ∧ g n = W.negY (a n) (b n)) := by
    by_cases e : x=i
    · exact (hg.ne (ha.negY hb hi) (fun h => hne ⟨e,h⟩)).mono fun _ h ee => h ee.2
    exact (hf.ne ha e).mono fun _ h ee => h ee.1
  let m := fun n => W.slope (f n) (a n) (g n) (b n)
  have hk : s.Near m (W.slope x i y j) := by
    by_cases e : x=i
    · have hfix (k : ℕ) : s.Near (fun _ => (k:D)) (k:D) := by
        have hl := hf.sub hf
        simp only [sub_self] at hl
        induction k with
        | zero => simpa using hl
        | succ k ih =>
          let _ := s.into.toAlgebra
          have ho : s.Near (fun _ => (1:D)) 1 :=
            ⟨isAlgebraic_one,tendsto_const_nhds⟩
          simpa using ih.add ho
      have h2 := hfix 2
      have h3 := hfix 3
      norm_num at h2 h3
      unfold Affine.slope
      rw [ite_eq_left e,ite_eq_right (show y ≠ W.negY i j from fun h => hne ⟨e,h⟩)]
      refine ((((h3.mul hf.sq).add ((h2.mul hi.h₂).mul hf)).add hi.h₄).sub
        (hi.h₁.mul hg) |>.divide (hg.sub (hf.negY hg hi))).replace ?_
      filter_upwards [hn,hf.equ (e ▸ ha)] with n hn he
      simp only [m,Affine.slope,ite_eq_left he,ite_eq_right
        (show g n ≠ _ from fun h => hn ⟨he,h⟩)]
    rw [Affine.slope,ite_eq_right e]
    refine ((hg.sub hb).div (hf.sub ha) (sub_ne_zero.mpr e)).replace ?_
    filter_upwards [hf.ne ha e] with n hn
    exact (ite_eq_right hn).symm
  rw [Affine.Point.add_some hne,Affine.Point.some.injEq] at he
  have hX := (((hk.sq.add (hi.h₁.mul hk)).sub hi.h₂).sub hf).sub ha
  have hY := hX.negY ((hk.mul (hX.sub hf)).add hg) hi
  filter_upwards [hn,hX.equ (he.1.symm ▸ hr),hY.equ (he.2.symm ▸ ht)] with n hn hx hy
  intro p' q' o'
  rw [Affine.Point.add_some hn,Affine.Point.some.injEq]
  exact ⟨hx,hy⟩

end Approx

end
end PRank

import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxDigits
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxResolve

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

variable {c r b e n t z : ℕ} {w : Word} {p q : Pt}
lemma time_bound (c r b e t : ℕ) : (t:ℤ) ≤ R.T c r b e t := by
  have ht : (t:ℤ) ≤ (t:ℤ)^2 := by
    rcases Nat.eq_zero_or_pos t with h|h
    · simp [h]
    exact le_self_pow₀ (by omega) (by decide)
  have h0 : (1:ℤ) ≤ 1+e+(t:ℤ)^2 := by nlinarith [Int.natCast_nonneg e]
  have h1 : (t:ℤ) ≤ 1+e+(t:ℤ)^2 := by omega
  have h2 : 1 ≤ (R.C c r:ℤ) := by have := R.t2;have := R.leC c r;omega
  unfold T Tv
  exact h1.trans ((le_self_pow₀ h0 (by unfold A;omega : R.A r ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) h2).trans (le_add_of_nonneg_left (by positivity))))

def lifted (c r : ℕ) {c' r' : ℕ} (h : R.Lifts c' r') : (R.sys c r).Lift where
  cutoff _ e n := c'*(1+e+n)^r' + 1
  pr_cutoff := by
    open Primrec SFB.PR in
      exact add (mul (const _) (pow (add (add (const 1) (fst.comp snd)) (snd.comp snd))
        (const _))) (const 1)
  lift := by
    intro b e n t w p _ hw hr ht hp
    have hl : c'*(1+e+w.length)^r' < t :=
      lt_of_le_of_lt (show _ ≤ c'*(1+e+n)^r' by gcongr) ht
    have hl' : (c':ℤ)*(1+e+(w.length:ℤ))^r' < R.T c r b e t :=
      lt_of_lt_of_le (by exact_mod_cast hl) (R.time_bound c r b e t)
    obtain ⟨f,hf⟩ := h hr hl' ((R.link_iff c r).mp hp)
    exact ⟨R.pushPoly e f,fun z => R.push_word c r hf (R.T c r b e z)⟩

lemma push_mod {x y m : ℤ} (e : ℕ) (h : x ≡ y [ZMOD m]) (hp : ∀ i, p i ≡ q i [ZMOD m]) :
    ∀ i, R.push x e p i ≡ R.push y e q i [ZMOD m] := by
  intro i;fin_cases i
  · exact hp 0
  · exact hp 1
  exact (hp 2).add ((((Setup.eval_mod h R.f0).add ((Setup.eval_mod h R.fe).mul
    (Int.ModEq.refl (e:ℤ)))).add ((Setup.eval_mod h R.fx).mul (hp 0))).add
    ((Setup.eval_mod h R.fy).mul (hp 1)))

def moved (c r : ℕ) (D : R.Moves (R.sys c r)) : (R.sys c r).Moves where
  cut := D.cut
  step x := D.step x * modulus x.2.2
  pc := D.pc
  ps := by
    open Primrec SFB.PR in exact mul D.ps (mod (snd.comp snd))
  step_pos x := Nat.mul_pos (D.step_pos x) (modulus_pos _)
  move := by
    intro b e L t z hb ht hz hm
    have hd : (t:ℤ) ≡ z [ZMOD D.step (e,b,L)] := hm.of_dvd (by simp)
    have hc : (t:ℤ) ≡ z [ZMOD modulus L] := hm.of_dvd (by simp)
    have hT := (R.sys c r).T_mod b e hc
    obtain ⟨hg,ha⟩ := D.move hb ht hz hd
    constructor
    · intro w p hr hu hp
      obtain ⟨v,q,hq,hpq⟩ := hg hr hu ((R.link_iff c r).mp hp)
      refine ⟨v,_,R.push_link c r hq,?_⟩
      simpa only [R.push_pull] using R.push_mod e hT hpq
    intro a u i j n p h1 h2 hij hn hr hp
    obtain ⟨s,q,hq,hpq⟩ := ha h1 h2 hij hn hr ((R.link_iff c r).mp hp)
    refine ⟨s,_,R.push_link c r hq,?_⟩
    simpa only [R.push_pull] using R.push_mod e hT hpq

end Tilt

end
end SFD

import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxBridge

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

variable {W : ℕ → Prop} {c r : ℕ}
lemma digit_val (hs : R.Sound W c r) (hc : R.Complete W) (e b : ℕ) (hb : 2 ≤ b) :
    W e ↔ ∃ x y z : ℤ, (R.sys c r).val b e (dig b z) ![x,y,z] = 0 := by
  rw [R.digits hs hc hb e]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p 0,p 1,p 2,?_⟩
    rw [← p_eq]
    exact (R.value_iff _ _ _ _ _ _).mpr hp
  rintro ⟨x,y,z,h⟩
  exact ⟨![x,y,z],(R.value_iff _ _ _ _ _ _).mp h⟩

def filtered (S : Sys) (e b : ℕ) (L : Tests) (t : ℤ) (p : Pt) :=
  S.val b e t p = 0 ∧ test L (extend t p)
lemma filtered_iff (c r e b : ℕ) (L : Tests) (t : ℤ) (p : Pt) :
    filtered (R.sys c r) e b L t p ↔ (R.sys c r).ok b e L t p :=
  and_congr_left' (R.value_iff c r b e t p)

def Decision (W : ℕ → Prop) : Prop := by
  classical
  exact ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let test := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (v : Fin 4 → ℤ) => ∃ row ∈ D, ∀ a ∈ row, let r := (a.2.2.map (fun p => p.1 * ∏ i : Fin 4, (v i)^(p.2 i))).sum; (a.1 = true ↔ if a.2.1 = 0 then 0 < r else (a.2.1 : ℤ) ∣ r); ∃ h : (ℕ × ℕ × List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) → Bool, Computable h ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ let ok := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (p : Fin 3 → ℤ) => f t (p 0) (p 1) (p 2) ∧ test D ![t,p 0,p 1,p 2]; ∀ D, (h (e,b,D) = true ↔ ∃ t p, ok D t p)

def Projection (W : ℕ → Prop) : Prop := by
  classical
  exact ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let test := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (v : Fin 4 → ℤ) => ∃ row ∈ D, ∀ a ∈ row, let r := (a.2.2.map (fun p => p.1 * ∏ i : Fin 4, (v i)^(p.2 i))).sum; (a.1 = true ↔ if a.2.1 = 0 then 0 < r else (a.2.1 : ℤ) ∣ r); ∃ h : (ℕ × ℕ × List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) → (List ℤ ⊕ (ℤ × ℤ)), Computable h ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ let ok := fun (D : List (List (Bool × ℕ × List (ℤ × (Fin 4 → ℕ))))) (t : ℤ) (p : Fin 3 → ℤ) => f t (p 0) (p 1) (p 2) ∧ test D ![t,p 0,p 1,p 2]; ∀ D, (∀ l, h (e,b,D) = Sum.inl l → ∀ t, ((∃ p, ok D t p) ↔ t ∈ l)) ∧ ∀ a b₁, h (e,b,D) = Sum.inr (a,b₁) → b₁ ≠ 0 ∧ ∀ n : ℕ, ∃ p, ok D (a+b₁*n) p

theorem decision {c' r' : ℕ} (hs : R.Sound W c r) (hc : R.Complete W) (hl : R.Lifts c' r')
    (hm : R.Moves (R.sys c r)) : Decision W := by
  obtain ⟨f,hf,h⟩ := Sys.decide (R.lifted c r hl) (R.moved c r hm)
  refine ⟨(R.sys c r).G,(R.sys c r).degree R.Mpos,f,hf.to_comp,?_⟩
  intro e b hb
  refine ⟨R.digit_val hs hc e b hb,?_⟩
  intro _ L
  exact (h e b hb L).trans (exists_congr fun t => exists_congr fun p =>
    (R.filtered_iff c r e b L t p).symm)

theorem projection {c' r' : ℕ} (hs : R.Sound W c r) (hc : R.Complete W) (hl : R.Lifts c' r')
    (hm : R.Moves (R.sys c r)) : Projection W := by
  obtain ⟨f,hf,h⟩ := Sys.project (R.lifted c r hl) (R.moved c r hm)
  refine ⟨(R.sys c r).G,(R.sys c r).degree R.Mpos,f,hf.to_comp,?_⟩
  intro e b hb
  refine ⟨R.digit_val hs hc e b hb,?_⟩
  intro _ L
  obtain ⟨h1,h2⟩ := h e b hb L
  refine ⟨fun l hl t => (exists_congr (fun p => R.filtered_iff c r e b L t p)).trans (h1 l hl t),?_⟩
  intro a d hd
  exact ⟨(h2 a d hd).1,fun n =>
    (exists_congr (fun p => R.filtered_iff c r e b L (a+d*n) p)).mpr ((h2 a d hd).2 n)⟩

end Tilt

end
end SFD

import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedPlace
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedBuild
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedShort

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open Conjectures.CenterManuscripts.ModelOpenExistencePointed

theorem Conjectures.CenterManuscripts.ModelMarkedDegrees : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; let clean := fun l (n : ℕ) => ∃ w p q, one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q; ∀ l, one l → marked l → ∀ n : ℕ, 3 ≤ n → clean l n) := by
  apply reduceMarked
  intro v hv u hu hs n hn
  obtain ⟨E,c,a,b,p,q,hc,he,ho,hd,i⟩ := pointed_to_short_weierstrass hv u hu hs
  obtain ⟨w,r,s,hw,hreg,hdeg,j⟩ := MarkedBuild.fromShort ho ⟨c,a,b,hc,he,hd⟩ n hn
  exact ⟨w,_,_,hw.1,hreg,hdeg,iso_comp hv.1 ho.1 hw.1 i j⟩


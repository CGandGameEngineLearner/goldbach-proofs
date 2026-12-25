import Mathlib
import Conjectures.CenterManuscripts.ModelUnmarkedFamily
import Conjectures.CenterManuscripts.NodeEliminant
import Conjectures.CenterManuscripts.NodeRootAvoidance

set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.ModelUnmarkedSingular : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; let clean := fun l (n : ℕ) => ∃ w p q, one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → clean l (poly l).totalDegree) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso marked clean l hl hb hm
  obtain ⟨m, g, b, hb0, hw, hn, hs⟩ :=
    Conjectures.CenterManuscripts.ModelUnmarkedFamily l hl hb hm
  let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g))
  obtain ⟨P, d, c, hd, hp, he⟩ :=
    Conjectures.CenterManuscripts.NodeEliminant m T hw hn
  obtain ⟨x, hx, hr⟩ :=
    Conjectures.CenterManuscripts.NodeRootAvoidance m P (b * d) (mul_ne_zero hb0 hd) hp
  rw [map_mul] at hx
  obtain ⟨w, p, q, hw1, hdeg, hi, _, hbad⟩ := hs x (left_ne_zero_of_mul hx)
  refine ⟨w, p, q, hw1, ?_, hdeg, hi⟩
  intro u hu
  exact hr (u.1 + c * u.2) (he x (right_ne_zero_of_mul hx) u (hbad u hu))

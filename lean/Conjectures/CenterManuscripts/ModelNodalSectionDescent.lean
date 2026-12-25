import Mathlib
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Descent
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Infinity

/- Taoyu Zhu, section 6 of the manuscript in the frozen task.
We use generic equation and section comparisons from ModelProjectionEquation
and ModelProjectionHilbertFunction. The place arguments adapted from
ModelGenericSingularLifts are credited in the corresponding modules.
No enumeration of singularities enters the descent. -/

open Conjectures.CenterManuscripts.ModelProjectionEquation

theorem Conjectures.CenterManuscripts.ModelNodalSectionDescent : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; let evalL := fun (a : A) (u : L × L) => MvPolynomial.aeval ![u.1,u.2] (poly a); let Y := {u : L × L | evalL l u = 0 ∧ evalL D u ≠ 0}; let t := fun (i : Fin n) (u : L × L) => evalL (r i) u / evalL D u; let c := fun j : Fin m => algebraMap F L (algebraMap R F (MvPolynomial.X j)); let f := fun u : L × L => (∑ i : Fin n, c (Fin.castAdd n i) * t i u, ∑ i : Fin n, c (Fin.natAdd n i) * t i u); let S := Submodule.span L (insert (1 : Y → L) (insert (fun u : Y => u.val.1) (insert (fun u : Y => u.val.2) (Set.range (fun i : Fin n => fun u : Y => t i u.val))))); let P := fun k : ℕ => Submodule.span L {h : Y → L | ∃ p : MvPolynomial (Fin 2) L, p.totalDegree ≤ k ∧ ∀ u : Y, h u = MvPolynomial.aeval ![(f u.val).1,(f u.val).2] p}; ∀ k : ℕ, n ≤ k → ∀ h ∈ S^k, (∀ w ∈ W, ∃ a b : Y, a ≠ b ∧ f a.val = w ∧ f b.val = w ∧ h a = h b) → h ∈ P k) := by
  classical
  intro poly _ absq _ K _ one _ _ ev _ _ _ _ l hl _ _ n A D r V s h m R F g hg
    T L W evalL Y t c f S P k hk h₀ hh he
  let cd : CurveData := ⟨l,D,r,hl.1,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  let _ := planeCoord_isPrime cd.fL_irred
  obtain ⟨H,hw,hm⟩ := NodalJet.represent cd (k:=k) (h:=h₀) hh
  have eq := NodalPlaces.projection_eq cd g hg.2
  obtain ⟨p,hp,ep⟩ := NodalPlaces.affine_descent (cd:=cd) hl eq hw hm (by
    intro a b hab
    obtain ⟨u,v,huv,hu,hv,eh⟩ := he (a,b) hab
    exact ⟨u,v,huv,congrArg Prod.fst hu,congrArg Prod.snd hu,
      congrArg Prod.fst hv,congrArg Prod.snd hv,eh⟩)
  have hd := Conjectures.CenterManuscripts.ModelNodalSectionDescent.infinity
    cd hl p k hp (ep.symm ▸ hw) hk
  have eP : P k = ChartRanks.P cd k := ChartRanks.P_eq cd k
  rw [eP]
  exact NodalJet.finish cd hm hd ep

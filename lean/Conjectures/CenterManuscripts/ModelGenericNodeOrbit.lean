import Mathlib
import Conjectures.CenterManuscripts.ModelGenericSingularLifts
import Conjectures.CenterManuscripts.ModelOrderedPairOrbit

-- Zhu, section 6. Lift singularities to ordered collisions, then descend
-- the automorphism by equivariance of the two rational coordinates.
set_option maxHeartbeats 3500000 in
theorem Conjectures.CenterManuscripts.ModelGenericNodeOrbit : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; ∀ u ∈ W, ∀ v ∈ W, ∃ σ : L ≃ₐ[F] L, σ u.1 = v.1 ∧ σ u.2 = v.2) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso marked l hl hb hm
    n A D r V s hs m R F g hg T L W u hu v hv
  have lifts := Conjectures.CenterManuscripts.ModelGenericSingularLifts l hl hb hm D r hs g hg
  obtain ⟨a, ha, b, hb', hab, hau, hbu⟩ := lifts u hu
  obtain ⟨d, hd, e, he, hde, hdv, hev⟩ := lifts v hv
  obtain ⟨σ, hσ, _⟩ :=
    Conjectures.CenterManuscripts.ModelOrderedPairOrbit l hl.1 D r
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩ a b d e
      ⟨ha, hb', hab, hau.trans hbu.symm⟩ ⟨hd, he, hde, hdv.trans hev.symm⟩
  refine ⟨σ, ?_⟩
  have heval (p : MvPolynomial (Fin 2) ℤ) :
      σ (MvPolynomial.aeval ![a.1, a.2] p) = MvPolynomial.aeval ![d.1, d.2] p := by
    let φ : L →ₐ[ℤ] L := σ.toAlgHom.restrictScalars ℤ
    have hh : (fun i : Fin 2 => φ (![a.1, a.2] i)) = ![d.1, d.2] := by
      funext i
      fin_cases i
      · exact congrArg Prod.fst hσ
      · exact congrArg Prod.snd hσ
    change φ (MvPolynomial.aeval ![a.1, a.2] p) = _
    rw [MvPolynomial.comp_aeval_apply, hh]
  rw [← hau, ← hdv]
  constructor <;> dsimp only <;> rw [map_sum] <;> apply Finset.sum_congr rfl <;>
    intro i _ <;> rw [map_mul, map_div₀, heval, heval, σ.commutes]


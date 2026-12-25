import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection
import Conjectures.CenterManuscripts.NodeGeometricRank
import Conjectures.CenterManuscripts.NodeJacobianSpecialization
import Conjectures.CenterManuscripts.ModelPaddedExistence.Core
import Conjectures.CenterManuscripts.PlaneOneDegree

import Conjectures.CenterManuscripts.NodePrimitiveSlope
import Conjectures.CenterManuscripts.NodeProjectionSpread

set_option maxHeartbeats 4200000 in
private theorem incidenceAux : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let S := fun w => {u : K × K | ev w u = 0 ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly w)) = 0}; let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let target := fun l B n (e : Bool) w => absq w ∧ (poly w).totalDegree = n ∧ ∃ p q, iso l w p q ∧ (e = true → (∀ u, ¬ bad w u) → balanced l w p q B); ∀ l (B : List (ℚ × ℚ)) (e : Bool), one l → B.Nodup → (∀ u ∈ B, u ∈ Z l) → (e = false → B = []) → (e = true → ∀ u, ¬ bad l u) → let n := (poly l).totalDegree + B.length; let N := n*(n-3)/2; let G := target l B n e; (N = 0 ∧ ∃ w, G w ∧ S w = ∅) ∨ (2 ≤ N ∧ ∃ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∃ (b : R) (T : Finset (MvPolynomial (Fin 2) R)), let J := Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R))); let D := MvPolynomial (Fin 2) F ⧸ J; let K := AlgebraicClosure ℚ; let V := fun x : Fin m → ℚ => {u : K × K | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0}; b ≠ 0 ∧ IsDomain D ∧ FiniteDimensional F D ∧ Module.finrank F D = N ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → ∃ w, G w ∧ S w = V x)) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso S X balanced target l B e hl hb hz he hs n N G
  by_cases h : 4 ≤ n
  · right
    have hm : 4 * 1 ≤ n * (n - 3) := Nat.mul_le_mul h (by omega)
    have hN : 2 ≤ N := by unfold N; omega
    refine ⟨hN, ?_⟩
    obtain ⟨m,b,g,hb0,hj,hf,hne,hcard,hspec⟩ :=
      Conjectures.CenterManuscripts.NodeFixedSectionProjection l B e hl hb hz he hs h
    let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g))
    obtain ⟨hd,hfd,hr⟩ := Conjectures.CenterManuscripts.NodeGeometricRank m T hj hf hne
    refine ⟨m,b,T,hb0,hd,hfd,hr.trans hcard,?_⟩
    intro x hx
    obtain ⟨w,hw,hw'⟩ := hspec x hx
    exact ⟨w,hw,Conjectures.CenterManuscripts.NodeJacobianSpecialization m g x (poly w) hw'⟩
  · left
    have hd : 3 ≤ (poly l).totalDegree := Conjectures.CenterManuscripts.PlaneOneDegree l hl
    have hn : n = 3 := by unfold n at h ⊢; omega
    have hl3 : (poly l).totalDegree = 3 := by unfold n at hn; omega
    have hB : B = [] := List.length_eq_zero_iff.mp (by unfold n at hn; omega)
    refine ⟨by unfold N; rw [hn], l, ?_, ?_⟩
    · refine ⟨hl.1,hl3.trans hn.symm,Conjectures.CenterManuscripts.ModelPaddedExistenceCore.idMap,
        Conjectures.CenterManuscripts.ModelPaddedExistenceCore.idMap,
        Conjectures.CenterManuscripts.ModelPaddedExistenceCore.iso_refl (l:=l) hl.1,?_⟩
      intro _ _
      simp [balanced, hB]
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hh := (Conjectures.CenterManuscripts.ModelPaddedExistenceCore.ev_eq_eval_extK l u).symm.trans hu.1
      obtain ⟨i, hi⟩ := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.smooth_cubic_of_one
        (l:=l) hl hl3 u.1 u.2 hh
      apply hi
      rw [Conjectures.CenterManuscripts.ModelPaddedExistenceCore.extK, MvPolynomial.pderiv_map,
        MvPolynomial.eval_map]
      exact hu.2 i

set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.ModelNodeFamily : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let S := fun w => {u : K × K | ev w u = 0 ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly w)) = 0}; let proj := fun (c : ℚ) (u : K × K) => u.1 + (c : K)*u.2; let encoded := fun w c (f : Polynomial ℚ) => Set.BijOn (proj c) (S w) {z : K | Polynomial.aeval z f = 0}; let family := fun (N : ℕ) (G : List (ℤ × ℕ × ℕ) → Prop) => ∃ (m : ℕ) (b : MvPolynomial (Fin m) ℚ) (P : Polynomial (MvPolynomial (Fin m) ℚ)) (c : ℚ), b ≠ 0 ∧ P.natDegree = N ∧ ((N = 0 ∧ P = 1 ∧ b = 1) ∨ (2 ≤ N ∧ Irreducible P)) ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → ∃ w, G w ∧ encoded w c (P.map (MvPolynomial.eval x)); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let target := fun l B n (e : Bool) w => absq w ∧ (poly w).totalDegree = n ∧ ∃ p q, iso l w p q ∧ (e = true → (∀ u, ¬ bad w u) → balanced l w p q B); ∀ l (B : List (ℚ × ℚ)) (e : Bool), one l → B.Nodup → (∀ u ∈ B, u ∈ Z l) → (e = false → B = []) → (e = true → ∀ u, ¬ bad l u) → let n := (poly l).totalDegree + B.length; family (n*(n-3)/2) (target l B n e)) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso S proj encoded family X balanced target l B e hl hb hz he hs n
  rcases incidenceAux l B e hl hb hz he hs with
    ⟨hN,w,hw,hempty⟩ | ⟨hN,m,b,T,hb0,hd,hfd,hr,hspec⟩
  · refine ⟨0,1,1,0,one_ne_zero,Polynomial.natDegree_one.trans hN.symm,
      Or.inl ⟨hN,rfl,rfl⟩,?_⟩
    intro x _
    refine ⟨w,hw,?_⟩
    change S w = ∅ at hempty
    unfold encoded
    rw [hempty]
    simp [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn]
  · obtain ⟨c,P,hi,hdeg,hgen⟩ := Conjectures.CenterManuscripts.NodePrimitiveSlope m T hd hfd
    obtain ⟨a,ha,hspread⟩ := Conjectures.CenterManuscripts.NodeProjectionSpread m T c P hgen
    refine ⟨m,b*a,P,c,mul_ne_zero hb0 ha,hdeg.trans hr,Or.inr ⟨hN,hi⟩,?_⟩
    intro x hx
    rw [map_mul] at hx
    obtain ⟨w,hw,hS⟩ := hspec x (left_ne_zero_of_mul hx)
    refine ⟨w,hw,?_⟩
    unfold encoded
    have hS2 : S w = _ := hS
    rw [hS2]
    exact hspread x (right_ne_zero_of_mul hx)

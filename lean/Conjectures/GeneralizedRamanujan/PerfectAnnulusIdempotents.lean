import Conjectures.GeneralizedRamanujan.PerfectAnnulusIdempotents.Proof3
open scoped NormedField
open ResearchSupport.Defs.Ramanujan.C3.RigidAnnulus
theorem Conjectures.GeneralizedRamanujan.PerfectAnnulusIdempotents :
  (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [CharP K p] (Y : Type) [TopologicalSpace Y]
    (I : Type) (a b : I → ℝ) (t : I → Y → K),
    (∀ i, 0 < a i ∧ a i ≤ b i ∧ (∃ u : K, ‖u‖ = a i) ∧ (∃ u : K, ‖u‖ = b i) ∧
      Continuous (t i) ∧ Set.range (t i) = {z : K | ‖z‖ ∈ Set.Icc (a i) (b i)}) →
    ∀ f : BoundedContinuousFunction Y K, IsIdempotentElem f →
    f ∈ closure {g : BoundedContinuousFunction Y K | ∃ (i : I) (m : ℕ),
      g ^ (p ^ m) ∈ closure {h : BoundedContinuousFunction Y K |
        ∃ (q : Polynomial K) (n : ℕ), ∀ y, h y = q.eval (t i y) / (t i y)^n}} →
    f = 0 ∨ f = 1) := by
  intro p hp K kf hu hac hch Y hy I a b t ht f he hf
  let _ := ZMod.algebra K p
  let j := algebraMap (ZMod p) K
  let P (i : I) : Param Y K :=
    ⟨a i,b i,(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1,t i,
      (ht i).2.2.2.2.1,(ht i).2.2.2.2.2⟩
  let D (i : I) := (P i).chart j
  let S (i : I) := perfectClosure p (D i).analytic
  have hd : f ∈ closure (⋃ i, (S i : Set (BoundedContinuousFunction Y K))) := by
    refine closure_mono ?_ hf
    rintro g ⟨i,m,hm⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i,Subring.le_topologicalClosure _ ((le_iSup (rootsAt p (D i).analytic) m) ?_)⟩
    change g ^ p ^ m ∈ closure ((D i).finiteSums : Set (BoundedContinuousFunction Y K))
    refine closure_mono ?_ hm
    rintro x ⟨q,n,h⟩
    exact ⟨q,n,BoundedContinuousFunction.ext (fun y => ((P i).apply_laurent q n y).trans (h y).symm)⟩
  obtain ⟨i,hi⟩ := relative_descent S (fun _ => Subring.isClosed_topologicalClosure _) f hd he
  exact (D i).trivial f he (descends p _ (D i).closed f he hi)

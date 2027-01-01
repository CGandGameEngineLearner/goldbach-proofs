import Positive149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

theorem stays (S : Submodule ℂ (DoubleMat m)) (f g : ℝ → DoubleMat m)
    (hd : ∀ t, HasDerivAt f (g t) t) (h : f 0 ∈ S) (hg : ∀ t, g t ∈ S) (t : ℝ) :
    f t ∈ S := by
  by_contra hn
  obtain ⟨l,hl,hs⟩ := Submodule.exists_le_ker_of_notMem hn
  let p := l.toContinuousLinearMap.restrictScalars ℝ
  have k (x : ℝ) : HasDerivAt (fun y => p (f y)) 0 x := by
    have e : p (g x) = 0 := hs (hg x)
    rw [← e]
    exact p.hasFDerivAt.comp_hasDerivAt x (hd x)
  have a := is_const_of_deriv_eq_zero (fun x => (k x).differentiableAt) (fun x => (k x).deriv) t 0
  exact hl (a.trans (show p (f 0) = 0 from hs h))

theorem nil_flow (S : Submodule ℂ (DoubleMat m)) (A : End ℂ (DoubleMat m))
    (hn : IsNilpotent A) (hs : ∀ X ∈ S, A X ∈ S)
    (f : ℝ → DoubleMat m) (hd : ∀ t, HasDerivAt f (A (f t)) t) (h : f 0 ∈ S) :
    ∀ t, f t ∈ S := by
  obtain ⟨n,kn⟩ := hn
  have k : ∀ t, (A^n) (f t) ∈ S := by simp [kn]
  clear kn
  induction n with
  | zero => simpa using k
  | succ n ih =>
    apply ih
    have e (t : ℝ) : HasDerivAt (fun x => (A^n) (f x)) ((A^(n+1)) (f t)) t := by
      rw [pow_succ]
      exact ((LinearMap.toContinuousLinearMap (A^n : End ℂ _)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    refine stays S _ _ e ?_ k
    clear ih k e
    induction n with
    | zero => exact h
    | succ n a => rw [pow_succ'];exact hs _ a

#print axioms nil_flow

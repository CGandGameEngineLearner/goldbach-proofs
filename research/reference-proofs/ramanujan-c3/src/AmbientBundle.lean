import ShiftSpan
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]

def innerRational (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (i : I.I) : Subgroup G.group.adelic := by
  classical
  exact if h : i = I.neutral then (InnerPresentation.identity G.group).rational k
    else (J i h).rational k

def bundleFunctions : Set (I.I → G.group.adelic → ℂ) :=
  {x | ∃ K : BundleLevel G.group.adelic, ∀ i,
    PeriodicLevel (innerRational (k := k) I J i) Λ.subgroup K.group (x i)}

omit [IsTopologicalGroup G.group.adelic] in
theorem bundle_locally_fixed (x : I.I → G.group.adelic → ℂ) (hx : x ∈ bundleFunctions I J Λ) :
    LocallyFixed x := by
  obtain ⟨K,h⟩ := hx
  refine ⟨K.group,K.op,K.group.one_mem,?_⟩
  intro a ha
  funext i g
  change x i (g*a) = x i g
  simpa using (h i).1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _) g a ha

def ambientBundle : SmoothModule G.group.adelic :=
  shiftModule (bundleFunctions I J Λ) (bundle_locally_fixed I J Λ)


def periodicSpace {A : Type} [Group A] (Γ Ξ K : Subgroup A) : Submodule ℂ (A → ℂ) where
  carrier := {f | PeriodicLevel Γ Ξ K f}
  zero_mem' := ⟨by simp,∅,Set.finite_empty,by simp⟩
  add_mem' := by
    rintro f g ⟨a,s,hs,b⟩ ⟨c,t,ht,d⟩
    refine ⟨fun u hu v hv w x hx => by simp only [Pi.add_apply,a u hu v hv w x hx,c u hu v hv w x hx],
      s ∪ t,hs.union ht,?_⟩
    intro w hw
    by_cases he : f w = 0
    · obtain ⟨u,hu,v,hv,r,hr,h⟩ := d w (by simpa [he] using hw)
      exact ⟨u,hu,v,hv,r,Or.inr hr,h⟩
    · obtain ⟨u,hu,v,hv,r,hr,h⟩ := b w he
      exact ⟨u,hu,v,hv,r,Or.inl hr,h⟩
  smul_mem' := by
    rintro c f ⟨a,s,hs,b⟩
    exact ⟨fun u hu v hv w x hx => by simp only [Pi.smul_apply,a u hu v hv w x hx],
      s,hs,fun w hw => b w (fun e => hw (by simp [e]))⟩

omit [IsTopologicalGroup G.group.adelic] in
theorem function_level (K : BundleLevel G.group.adelic) (i : I.I) (f : G.group.adelic → ℂ)
    (hf : f ∈ cuspidalComponents k I J Λ K.group i) :
    PeriodicLevel (innerRational (k := k) I J i) Λ.subgroup K.group f := by
  classical
  have aux {a : InnerCocycle G.group} (P : InnerPresentation a) :
      innerCuspSpace k P Λ K.group ≤ periodicSpace (P.rational k) Λ.subgroup K.group :=
    Submodule.span_le.mpr (fun _ h => h.1)
  unfold cuspidalComponents at hf
  unfold innerRational
  split at hf <;> rename_i h <;> simp only [h,↓reduceDIte] <;> exact aux _ hf

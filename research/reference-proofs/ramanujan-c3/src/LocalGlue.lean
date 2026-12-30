import CosetModule
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]


open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear



variable (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) (i : I.I)

def localLevel {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n)
    (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) :=
  K.group.comap (atPlace G.group.level v)

omit [IsTopologicalGroup G.group.adelic] in
theorem localLevel_open : IsOpen (localLevel G v K : Set (G.group.localPoints v)) :=
  K.op.preimage (LocalExtraction.continuous_atPlace G.group.level v)

theorem oneCell_fixed (a : G.group.adelic) (ha : a ∈ K.group) :
    (ambientBundle I J Λ).π a (oneCell I J Λ K i 1) = oneCell I J Λ K i 1 := by
  apply Subtype.ext
  funext j g
  let Γ := innerRational (k := k) I J i
  let f : I.I → G.group.adelic → ℂ := Pi.single i (deltaCell Γ Λ.subgroup K.group 1)
  change f j (g*a) = f j g
  by_cases h : j = i
  · subst j
    simp only [f,Pi.single_eq_same]
    simpa using (delta_periodic Γ Λ.subgroup K.group Λ.central 1).1
      1 Γ.one_mem 1 Λ.subgroup.one_mem g a ha
  · simp [f,Pi.single_eq_of_ne h]

def localGlue : (cosetModule (localLevel G v K) (localLevel_open v K)).V →ₗ[ℂ]
    (ambientAt I J Λ v).V :=
  orbitPush (localLevel G v K) (ambientAt I J Λ v).π (oneCell I J Λ K i 1)

theorem glue_fixed (a : G.group.localPoints v) (ha : a ∈ localLevel G v K) :
    (ambientAt I J Λ v).π a (oneCell I J Λ K i 1) = oneCell I J Λ K i 1 :=
  oneCell_fixed I J Λ K i (atPlace G.group.level v a) ha

theorem glue_equivariant (a : G.group.localPoints v)
    (f : (cosetModule (localLevel G v K) (localLevel_open v K)).V) :
    localGlue I J Λ v K i ((cosetModule (localLevel G v K) (localLevel_open v K)).π a f) =
      (ambientAt I J Λ v).π a (localGlue I J Λ v K i f) :=
  orbit_equivariant _ _ _ (glue_fixed I J Λ v K i) a f

theorem glue_unit :
    localGlue I J Λ v K i (Finsupp.single (↑(1 : G.group.localPoints v) :
      G.group.localPoints v ⧸ localLevel G v K) (1 : ℂ)) = oneCell I J Λ K i 1 := by
  have h := orbit_single _ _ _ (glue_fixed I J Λ v K i) 1 1
  rw [map_one,one_smul] at h
  exact h

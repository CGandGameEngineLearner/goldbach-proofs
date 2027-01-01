import TraceEquiv123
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

theorem cell_off (j : I.I) (hj : j ≠ i) (a g : G.group.adelic) :
    ambientValue I J Λ j g ((ambientBundle I J Λ).π a (oneCell I J Λ K i 1)) = 0 := by
  let f : I.I → G.group.adelic → ℂ :=
    Pi.single i (deltaCell (innerRational (k := k) I J i) Λ.subgroup K.group 1)
  change f j (g*a) = _
  simp [f,hj]

def fiberEntry (j : I.I) (g : G.group.adelic) (q : G.group.localPoints v ⧸ localLevel G v K) : ℂ :=
  if j = i then Nat.card (orbitFiber (innerRational (k := k) I J i) Λ.subgroup K.group
      (g * atPlace G.group.level v q.out)) else 0

theorem trace_entry (j : I.I) (g : G.group.adelic) (q : G.group.localPoints v ⧸ localLevel G v K)
    (c : ℂ) :
    ambientValue I J Λ j g (traceGlue I J Λ v K i (Finsupp.single q c)) =
      c * fiberEntry I J Λ v K i j g q := by
  unfold fiberEntry
  rw [← QuotientGroup.out_eq' q] -- rewrite the argument, keeping the chosen representative
  by_cases hj : j = i
  · subst j
    rw [traceGlue_value,QuotientGroup.out_eq',ite_eq_left rfl]
  rw [ite_eq_right hj,mul_zero]
  let T := ambientValue I J Λ j g
  let w := glueWeight I J Λ K i
  have z := congrArg (fun x : (ambientBundle I J Λ).V => T (w • x)) (glue_basis I J Λ v K i q.out c)
  refine z.trans ?_
  dsimp only [T]
  simp only [map_smul,cell_off I J Λ K i j hj,smul_zero]

#print axioms trace_entry

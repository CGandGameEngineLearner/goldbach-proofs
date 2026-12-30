import RationalNodes120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  {U : GroupModel F n} (j : U.geom ≤ P.model.geom)

theorem finite_rational_test [Infinite F] (hs : SplitModel U) :
    ∃ T : Set (U.points F), T.Finite ∧ ∀ y : ℕ → G.group.adelic,
      (∀ r ∈ T, EntryLimit G.group (fun m => translated P j (y m) (U.diagonal k r))) →
        ∀ K : BundleLevel G.group.adelic, ∀ u : U.adelic, ∀ᶠ m in atTop,
          translated P j (y m) u ∈ K.group := by
  classical
  let b := Infinite.natEmbedding F
  obtain ⟨S,ha⟩ := split_axes U k hs
  obtain ⟨d,hd⟩ := common_bound k P j ha b
  have hn (c : S) (i : ℕ) := rational_node k (ha.2.1 c c.property).1 (b i)
  choose r hr using hn
  let _ := ha.1.fintype
  let q := fun p : S × Fin (d+1) => r p.1 p.2
  refine ⟨Set.range q,Set.finite_range _,?_⟩
  intro y h K
  have he : ∀ c ∈ S, SampleTest k P j b d c y := by
    intro c hc i hi
    have eq := h _ (Set.mem_range_self (f := q) (⟨c,hc⟩,⟨i,Finset.mem_range.mp hi⟩))
    change EntryLimit G.group (fun m => translated P j (y m) (U.diagonal k (r ⟨c,hc⟩ i))) at eq
    rw [hr] at eq
    exact eq
  let L := eventualSubgroup (P.transfer.toMulEquiv.toMonoidHom.comp (adelicMap j)) K.group y
  have hl : ⊤ ≤ L := ha.2.2 L fun c hc t => level_limit G.group K _ (hd y he c hc t)
  exact fun u => hl (Subgroup.mem_top u)
#print axioms finite_rational_test

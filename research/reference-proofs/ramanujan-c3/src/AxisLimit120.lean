import FiniteNodes120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  {U : GroupModel F n} (j : U.geom ≤ P.model.geom)

def SampleTest (b : ℕ ↪ F) (d : ℕ) (c : Adeles F → U.adelic) (y : ℕ → G.group.adelic) : Prop :=
  ∀ i ∈ Finset.range (d+1), EntryLimit G.group
    (fun m => translated P j (y m) (c (globalDiagonal k (b i))))

theorem axis_limit {c : Adeles F → U.adelic} (hc : PolynomialAxis U c) (b : ℕ ↪ F) :
    ∃ d : ℕ, ∀ y : ℕ → G.group.adelic, SampleTest k P j b d c y →
      ∀ t : Adeles F, EntryLimit G.group (fun m => translated P j (y m) (c t)) := by
  obtain ⟨d,hd⟩ := finite_nodes k hc b
  refine ⟨d,?_⟩
  intro y hs t r
  let S := Finset.range (d+1)
  let z := fun i => c (globalDiagonal k (b i))
  have hw := weight_sum k b S (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)) t
  have ha := weighted_limit S _ hw
    (fun i m => slot G.group (translated P j (y m) (z i)) r) (slot G.group 1 r)
    (fun i hi => hs i hi r)
  exact ha.congr' (Eventually.of_forall fun m =>
    (transfer_mix P j (y m) (c t) z S (weight k b S t) (hd t) r).symm)

theorem common_bound {S : Set (Adeles F → U.adelic)} (ha : Axes U S ⊤) (b : ℕ ↪ F) :
    ∃ d : ℕ, ∀ y : ℕ → G.group.adelic, (∀ c ∈ S, SampleTest k P j b d c y) →
      ∀ c ∈ S, ∀ t : Adeles F, EntryLimit G.group (fun m => translated P j (y m) (c t)) := by
  classical
  have hx := fun (c : S) => axis_limit k P j (ha.2.1 c c.property).1 b
  choose D hd using hx
  let _ := ha.1.fintype
  let d := Finset.univ.sup D
  refine ⟨d,?_⟩
  intro y h c hc
  apply hd ⟨c,hc⟩ y
  intro i hi
  have le : D ⟨c,hc⟩ ≤ d := Finset.le_sup (Finset.mem_univ _)
  exact h c hc i (Finset.range_mono (Nat.succ_le_succ le) hi)
#print axioms common_bound

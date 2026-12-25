module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Pull

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive elimInr (M : SubmoduleSystem.{u} R) : Type u
  | elimBound (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → elimInr M) (j : Fin m) : elimInr M

structure SubmoduleSystemSubElimInrDepthData (M : SubmoduleSystem.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → elimInr M

variable {M : SubmoduleSystem.{u} R}

def elimInr.depth : elimInr M → ℕ
  | .elimBound _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def elimInr.elimInr_49 : elimInr M → SubmoduleSystemSubElimInrDepthData M
  | .elimBound n m T x _ => ⟨n, m, T, x⟩

namespace SubmoduleSystemSubElimInrDepthData
variable (g : SubmoduleSystemSubElimInrDepthData M)

def elimBound (j : Fin g.m) : elimInr M := .elimBound g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def natDegreeIdentity : Submodule R (elimInr M → M.W) := pull (Sum.elim g.x g.elimBound) g.T

def pre : Submodule R (elimInr M → M.W) := pull g.x (g.T.map (selImpl R Sum.inl))

@[simp] theorem elimBoundEqG (j : Fin g.m) : (g.elimBound j).elimInr_49 = g := rfl

theorem injectiveElimBound : Injective g.elimBound := fun _ _ h => by simpa [elimBound] using h

theorem elimInrLtDepth (i : Fin g.n) : (g.x i).elimInr_49.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).elimInr_49.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def elimInr_4 : Set (elimInr M) := {a | a.elimInr_49 ≠ g}

variable {g} {h : SubmoduleSystemSubElimInrDepthData M}

theorem rangeSubsetElimInr (hd : h.depth ≤ g.depth) : range h.x ⊆ g.elimInr_4 := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.elimInrLtDepth i) (not_lt.2 hd)

theorem subringElimInr (hd : h.depth ≤ g.depth) (hNeInProof : h ≠ g) : subringInProof_3 M g.elimInr_4 h.natDegreeIdentity :=
  subringPull (by rw [Sum.range_eq]; exact union_subset (rangeSubsetElimInr hd) (range_subset_iff.2 fun _ => hNeInProof)) _

end SubmoduleSystemSubElimInrDepthData

variable (c : M.RealZMODCondition)

def conj (G : Finset (SubmoduleSystemSubElimInrDepthData M)) : Submodule R (elimInr M → M.W) := G.inf SubmoduleSystemSubElimInrDepthData.natDegreeIdentity

theorem conjBound {G H : Finset (SubmoduleSystemSubElimInrDepthData M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def ValuationCondition (G : Finset (SubmoduleSystemSubElimInrDepthData M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (SubmoduleSystemSubElimInrDepthData M)} {A B : Submodule R (elimInr M → M.W)}

theorem ValuationCondition.mvPolynomialNeAeval_2 [DecidableEq (SubmoduleSystemSubElimInrDepthData M)] (hG : ValuationCondition c G) (hH : ValuationCondition c H) : ValuationCondition c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).relBound_17 (conjBound (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).relBound_17 (conjBound (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem ValuationCondition.insertUpdate [DecidableEq (SubmoduleSystemSubElimInrDepthData M)] (hG : ValuationCondition c G) {g : SubmoduleSystemSubElimInrDepthData M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : ValuationCondition c (insert g G) := by
  intro h hh
  refine Le.relBound_17 ?_ (conjBound (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem ValuationCondition.valuationCondition_3 (hG : ValuationCondition c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : ValuationCondition c H := by
  refine fun h hh => (hG h (hHG hh)).relBound_17 (conjBound fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem ValuationCondition.conjErase [DecidableEq (SubmoduleSystemSubElimInrDepthData M)] (hG : ValuationCondition c G) {g : SubmoduleSystemSubElimInrDepthData M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : subringInProof_3 M g.elimInr_4 A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : subringInProof_3 M g.elimInr_4 (conj (G.erase g)) := subringInf _ fun h hh =>
    SubmoduleSystemSubElimInrDepthData.subringElimInr (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.natDegreeIdentity := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).relBound_17 <| conjBound fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (SubmoduleSystemSubElimInrDepthData.rangeSubsetElimInr le_rfl) g.injectiveElimBound (fun j h => h rfl) (e ▸ h)
  exact (hC.pullOfLe.degreeOfLeN hpre).trans key

theorem ValuationCondition.conjInProof_60 (hG : ValuationCondition c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → subringInProof_3 M g.elimInr_4 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | hNeInProof
    · exact h.relBound_17 (conjBound (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image SubmoduleSystemSubElimInrDepthData.depth hNeInProof
      obtain ⟨hg, hMulEqMulNonneg⟩ := Finset.mem_sdiff.1 hg
      have hmax' : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases hkH : k ∈ H
        · exact hd g hg hMulEqMulNonneg k hkH
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, hkH⟩)
      have hsub := Finset.erase_subset g G
      have hgood : ValuationCondition c (G.erase g) := hG.valuationCondition_3 hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun hNeInProof => hn (Finset.mem_erase.2 ⟨hNeInProof, hk⟩)
        exact hmax' l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) hgood (Finset.subset_erase.2 ⟨hHG, hMulEqMulNonneg⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.conjErase hg hmax' (hA g hg hMulEqMulNonneg) h)

def ValuationConditionConjCondition (c : M.RealZMODCondition) (A : Submodule R (elimInr M → M.W)) : Prop := ∃ G, ValuationCondition c G ∧ Le c (conj G) A

theorem valuationSubringInProof_33 : ValuationConditionConjCondition c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), subringTopUniv⟩

theorem ValuationConditionConjCondition.depthInProof_13 (h : ValuationConditionConjCondition c A) (hAB : Le c A B) : ValuationConditionConjCondition c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem ValuationConditionConjCondition.mono (h : ValuationConditionConjCondition c A) (hAB : A ≤ B) : ValuationConditionConjCondition c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.pullInProof hAB⟩

theorem ValuationConditionConjCondition.degreeOfLeN (hA : ValuationConditionConjCondition c A) (hB : ValuationConditionConjCondition c B) : ValuationConditionConjCondition c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.mvPolynomialNeAeval_2 hH, (hA.relBound_17 (conjBound Finset.subset_union_left)).degreeOfLeN
    (hB.relBound_17 (conjBound Finset.subset_union_right))⟩

theorem conjInProof_49 {g : SubmoduleSystemSubElimInrDepthData M} (hg : g ∈ G) : Le c (conj G) g.natDegreeIdentity :=
  (subringPull (subset_univ _) g.T).pullOfLe.relBound_17 (Finset.inf_le hg)

theorem ValuationConditionConjCondition.natDegreeIdentity {g : SubmoduleSystemSubElimInrDepthData M} (h : ValuationConditionConjCondition c g.pre) : ValuationConditionConjCondition c g.natDegreeIdentity := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insertUpdate (hG.conjInProof_60 (Finset.filter_subset _ _) ?_ ?_ h),
    conjInProof_49 (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have hKLeG : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 hKLeG)
  · intro k hk hn
    exact subringPull (SubmoduleSystemSubElimInrDepthData.rangeSubsetElimInr (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem ValuationConditionConjCondition.aevalIdentity_74 {g : SubmoduleSystemSubElimInrDepthData M} (hg : g.n = 0) (hA : subringInProof_3 M (range g.elimBound) A) (h : ValuationConditionConjCondition c A) : Le c g.natDegreeIdentity A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [SubmoduleSystemSubElimInrDepthData.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [SubmoduleSystemSubElimInrDepthData.pre, frameIff, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : ValuationCondition c (insert g G) := hG.insertUpdate (hpre ▸ subringTopUniv)
  have key := hG'.conjInProof_60 (H := {g}) (by simp) (by simp [hd]) ?_ (h.relBound_17 (conjBound (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end ArithmeticProofFramework.ElimCompMapPullTheory

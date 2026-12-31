
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Residue


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
namespace Building
open IsLocalRing Submodule Module
open scoped Pointwise
variable [IsFractionRing R F]
variable [IsDomain R] [IsDiscreteValuationRing R]


/-- Include both endpoints of the period, in descending order. -/
abbrev CompletePeriod (hp : Irreducible π) (L : Full n R F) :=
  {f : Fin (n+1) → Set.Icc (uniform F hp • L.val) L.val // StrictAnti f}

abbrev FullFlag (n : ℕ) (k : Type*) [Field k] :=
  {f : Fin (n+1) → Submodule k (Fin n → k) // StrictAnti f}

variable (hp : Irreducible π) (L : Full n R F)

def flags : CompletePeriod hp L ≃ FullFlag n (ResidueField R) where
  toFun f := ⟨residueInterval hp L ∘ f.val,(residueInterval hp L).strictMono.comp_strictAnti f.prop⟩
  invFun f := ⟨(residueInterval hp L).symm ∘ f.val,
    (residueInterval hp L).symm.strictMono.comp_strictAnti f.prop⟩
  left_inv _ := Subtype.ext (funext fun _ => OrderIso.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (funext fun _ => OrderIso.apply_symm_apply _ _)

theorem flag_dimensions {k : Type*} [Field k] (f : FullFlag n k) (i : Fin (n+1)) :
    finrank k (f.val i) = n - i.val := by
  let r : Fin (n+1) → Fin (n+1) := fun j => ⟨finrank k (f.val j.rev),by
    have h := (f.val j.rev).finrank_le
    simpa using Nat.lt_succ_of_le h⟩
  have hr : StrictMono r :=
    fun _ _ h => Submodule.finrank_lt_finrank_of_lt (f.prop (Fin.rev_lt_rev.mpr h))
  have he : r i.rev = i.rev := le_antisymm hr.apply_le hr.le_apply
  have eq : finrank k (f.val i.rev.rev) = i.rev.val := congrArg Fin.val he
  rw [Fin.rev_rev,Fin.val_rev] at eq
  exact eq.trans (by omega)

variable [NeZero n]

theorem intermediate_full (A : Set.Icc (uniform F hp • L.val) L.val) :
    IsFullLattice F A.val := by
  have := L.property
  have := IsLattice.finite F L.val
  have := isNoetherian_of_le A.prop.2
  have := IsLattice.of_fg F (Module.Finite.iff_fg.mp (inferInstance : Module.Finite R A.val))
  have low : IsFullLattice F (uniform F hp • L.val) := by
    obtain ⟨g,hg⟩ := lattice_surjective L
    rw [← hg, ← lattice_scale]
    exact lattice_full _
  exact IsFullLattice.of_le F A.prop.1

/-- Every complete period comes from a single adapted frame. This proves
realization in the building also for flags constructed over the residue field. -/
theorem realize_period (f : CompletePeriod hp L) :
    ∃ g : G n F, lattice R g = L.val ∧
      ∀ i : Fin (n+1), chain hp g i.val = (f.val i).val := by
  obtain ⟨t,ht⟩ := lattice_surjective L
  choose A hA using fun i : Fin n => lattice_surjective
    (⟨_,intermediate_full hp L (f.val i.castSucc)⟩ : Full n R F)
  change ∀ i : Fin n, lattice R (A i) = (f.val i.castSucc).val at hA
  have hlt {i j : Fin (n+1)} (h : i < j) :
      (f.val j).val < (f.val i).val := f.prop h
  have hc (i j : Fin n) : lattice R (A i) ≤ lattice R (A j) ∨
      lattice R (A j) ≤ lattice R (A i) := by
    rw [hA,hA]
    rcases le_total i.castSucc j.castSucc with h|h
    · exact Or.inr (f.prop.antitone h)
    · exact Or.inl (f.prop.antitone h)
  have hr (i : Fin n) : uniform F hp • lattice R t < lattice R (A i) ∧
      lattice R (A i) ≤ lattice R t := by
    rw [ht,hA]
    exact ⟨lt_of_le_of_lt (f.val (Fin.last n)).prop.1 (hlt (Fin.castSucc_lt_last i)),(f.val _).prop.2⟩
  obtain ⟨g,hg,hk⟩ := adapt_family hp t A hc hr (fun g i => adapted_single hp g (A i)) .univ
  choose k H using fun i => hk i (Finset.mem_univ i)
  have hm : StrictMono k := by
    intro i j hij
    have e : chain hp g (k j).val < chain hp g (k i).val := by
      rw [H,H,hA,hA]
      exact hlt (Fin.castSucc_lt_castSucc_iff.mpr hij)
    by_contra! h
    exact e.not_ge ((diag_le hp _ _ g).mpr (cut_le h))
  refine ⟨g,hg.trans ht,fun i => ?_⟩
  induction i using Fin.lastCases with
  | cast i =>
    have hi : k i = i := le_antisymm hm.apply_le hm.le_apply
    exact (congrArg (fun j : Fin n => chain hp g j.val) hi.symm).trans ((H i).trans (hA i))
  | last =>
    rw [Fin.val_last,chain_period,chain_start,hg,ht]
    refine le_antisymm (f.val _).prop.1 ?_
    have h0 := flag_dimensions (flags hp L f) (Fin.last n)
    have hl : residueInterval hp L (f.val (Fin.last n)) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [Fin.val_last,Nat.sub_self] at h0
      exact h0
    have ee := (residueInterval hp L).symm_apply_apply (f.val (Fin.last n))
    rw [hl] at ee
    rw [← ee]
    change (reduceLattice L).ker.map L.val.subtype ≤ _
    rw [ reduction_ker hp, map_comap_subtype]
    exact inf_le_right

/-- Every choice of frame of L in turn gives a complete residue flag. -/
def framedPeriod (g : G n F) (hg : lattice R g = L.val) : CompletePeriod hp L := by
  have ant : StrictAnti (fun i : Fin (n+1) => chain hp g i.val) :=
    fun _ j h => chain_strict hp g h (Nat.le_of_lt_succ j.isLt)
  have H (i : Fin (n+1)) : chain hp g i.val ∈ Set.Icc (uniform F hp • L.val) L.val := by
    have h₁ : chain hp g n ≤ chain hp g i.val := by
      rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with h|h
      · rw [h]
      · exact (chain_strict hp g h le_rfl).le
    have h₂ : chain hp g i.val ≤ chain hp g 0 := by
      rcases (Nat.zero_le i.val).eq_or_lt with h|h
      · rw [← h]
      · exact (chain_strict hp g h (Nat.le_of_lt_succ i.isLt)).le
    rw [chain_period,chain_start,hg] at h₁
    rw [chain_start,hg] at h₂
    exact ⟨h₁,h₂⟩
  exact ⟨fun i => ⟨chain hp g i.val,H i⟩,fun i j h => ant (show i < j from h)⟩

theorem flag_realization (f : FullFlag n (ResidueField R)) :
    ∃ (g : G n F) (hg : lattice R g = L.val), flags hp L (framedPeriod hp L g hg) = f := by
  obtain ⟨g,hg,h⟩ := realize_period hp L ((flags hp L).symm f)
  exact ⟨g,hg,(flags hp L).eq_symm_apply.mp
    (Subtype.ext (funext fun i => Subtype.ext (h i)))⟩

end Building
end
end LanglandsGroups.HigherRankBT

import DetNorm
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def SameRadius (A : End ℂ V) : Prop :=
  ∀ a b : ℂ, A.HasEigenvalue a → A.HasEigenvalue b → ‖a‖ = ‖b‖

theorem radius_unit {A : End ℂ V} (h : SameRadius A) (hd : ‖LinearMap.det A‖ = 1) :
    UnitRoots A := by
  intro x hx z he
  have hz : A.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector
    (show A.HasEigenvector z x from ⟨End.mem_eigenspace_iff.mpr he,hx⟩)
  have e (s : Multiset ℂ) (hs : s ≤ A.charpoly.roots) : ‖s.prod‖ = ‖z‖ ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : a ∈ A.charpoly.roots := Multiset.mem_of_le hs (Multiset.mem_cons_self a s)
      have ea := (End.hasEigenvalue_iff_isRoot_charpoly A a).mpr
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp ha)
      rw [Multiset.prod_cons,norm_mul,h a z ea hz,ih ((Multiset.le_cons_self s a).trans hs),
        Multiset.card_cons,pow_succ']
  have hp : A.charpoly.roots.card ≠ 0 := by
    have hm := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly A z).mp hz)
    intro e
    rw [Multiset.card_eq_zero.mp e] at hm
    exact Multiset.notMem_zero _ hm
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly),e _ le_rfl] at hd
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) hp).mp (by simpa using hd)

omit [FiniteDimensional ℂ V] in
theorem restrict_roots {A : End ℂ V} (h : UnitRoots A) (L : Submodule ℂ V)
    (hl : ∀ x ∈ L, A x ∈ L) : UnitRoots (A.restrict (fun x hx => hl x hx)) := by
  intro x hx z he
  exact h x.val (fun e => hx (Subtype.ext e)) z (congrArg Subtype.val he)

omit [FiniteDimensional ℂ V] in
theorem unipotent_roots {A : End ℂ V} (h : IsNilpotent (A-1)) : UnitRoots A := by
  intro x hx z he
  have he' : (A - 1).HasEigenvalue (z-1) := End.hasEigenvalue_of_hasEigenvector
    (show (A - 1).HasEigenvector (z-1) x from ⟨End.mem_eigenspace_iff.mpr
      (by simp [he,sub_smul]),hx⟩)
  have hz := (he'.isNilpotent_of_isNilpotent h).eq_zero
  rw [sub_eq_zero.mp hz,norm_one]

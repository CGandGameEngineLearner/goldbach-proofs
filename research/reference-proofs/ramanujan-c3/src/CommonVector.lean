import StructureAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem common_vector (D G : End K V) (hc : Commute D G) (z : K)
    (hz : D.HasEigenvalue z) :
    ∃ a : K, ∃ v : V, v ≠ 0 ∧ D v = z • v ∧ G v = a • v := by
  let E := D.eigenspace z
  have hi : ∀ x ∈ E, G x ∈ E := by
    intro x hx
    apply End.mem_eigenspace_iff.mpr
    rw [show D (G x) = G (D x) from DFunLike.congr_fun hc.eq x,
      End.mem_eigenspace_iff.mp hx,map_smul]
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hz
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (G.restrict hi)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  exact ⟨a,v.val,fun e => hv.2 (Subtype.ext e),End.mem_eigenspace_iff.mp v.property,
    congrArg Subtype.val hv.apply_eq_smul⟩

omit [IsAlgClosed K] in
theorem finite_powers (s : Set K) (hs : s.Finite) (z a : K) (ha : a ≠ 0) (hz : z ≠ 0)
    (h : ∀ m : ℕ, a * z ^ m ∈ s) : z ^ (Nat.card s).factorial = 1 := by
  classical
  let : Fintype s := hs.fintype
  let f (i : Fin ((Nat.card s) + 1)) : s := ⟨_,h i⟩
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin,Nat.card_eq_fintype_card]; omega)
  have aux (i j : Fin ((Nat.card s) + 1)) (hlt : i < j) (he : f i = f j) : z ^ (Nat.card s).factorial = 1 := by
    have eq : z ^ i.val = z ^ j.val := mul_left_cancel₀ ha (congrArg Subtype.val he)
    have h1 : z ^ (j.val-i.val) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i.val hz)
      rw [← pow_add,Nat.add_sub_of_le hlt.le,mul_one,eq]
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < j.val-i.val by omega)
      (show j.val-i.val ≤ (Nat.card s) by omega)
    rw [hk,pow_mul,h1,one_pow]
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact aux i j hlt e
  · exact aux j i hlt e.symm

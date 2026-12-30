import Central168
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

theorem constant_double (b : A.bi) (a : Lattice r) (z : A.Z) (q : G ⧸ A.K)
    (hq : z.val⁻¹ • q ∈ A.double a) : b.val q = b.val (z.val • (↑(A.t a) : G ⧸ A.K)) := by
  obtain ⟨k,hk,e⟩ := hq
  change k • (↑(A.t a) : G ⧸ A.K) = z.val⁻¹ • q at e
  have he := congrArg (fun p : G ⧸ A.K => z.val • p) e
  rw [smul_inv_smul,← mul_smul,← A.comm z,mul_smul] at he
  rw [← he,b.property k hk]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

theorem remove_double (b : A.bi) (a : Lattice r) (z : A.Z) (q : G ⧸ A.K)
    (h : q ∈ b.val.support) (hq : z.val⁻¹ • q ∈ A.double a) :
    (b - b.val q • A.centralTranslate z (A.charFn ho hc a) : A.bi).val.support ⊂
      b.val.support := by
  let d := b - b.val q • A.centralTranslate z (A.charFn ho hc a)
  have hd (p : G ⧸ A.K) : d.val p =
      b.val p - b.val q * (if z.val⁻¹ • p ∈ A.double a then 1 else 0) := by
    change b.val p - b.val q * A.translateCoeff (A.charFn ho hc a) z.val p = _
    rw [translate_read,A.char_apply]
    simp only [A.cosets_iff]
  have he (p : G ⧸ A.K) (hp : z.val⁻¹ • p ∈ A.double a) : d.val p = 0 := by
    rw [hd,ite_eq_left hp,mul_one,A.constant_double b a z p hp,A.constant_double b a z q hq,sub_self]
  change d.val.support ⊂ _
  constructor
  · intro p hp
    rw [Finsupp.mem_support_iff] at hp ⊢
    by_cases ht : z.val⁻¹ • p ∈ A.double a
    · exact (hp (he p ht)).elim
    · simpa only [hd,ite_eq_right ht,mul_zero,sub_zero] using hp
  · exact fun sub => (Finsupp.mem_support_iff.mp (sub h)) (he q hq)
#print axioms remove_double

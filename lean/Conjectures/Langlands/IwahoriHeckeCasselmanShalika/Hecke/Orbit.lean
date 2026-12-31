
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The left cosets making up a Hecke double coset. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}

/-- The point stabilizer in H is the intersection with the conjugate of J. -/
theorem stabilizer_eq (H J : Subgroup G) (x : G) :
    MulAction.stabilizer H (QuotientGroup.mk x : G ⧸ J) =
      (ConjAct.toConjAct x • J).subgroupOf H := by
  ext a
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]
  change (QuotientGroup.mk (a.val * x) : G ⧸ J) = QuotientGroup.mk x ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

/-- The set of left J-cosets in HxJ, in the form used by FLT. -/
def pieces (H J : Subgroup G) (x : G) : Set (G ⧸ J) :=
  QuotientGroup.mk '' ((H : Set G) * {x})

theorem pieces_eq_orbit (H J : Subgroup G) (x : G) :
    pieces H J x = MulAction.orbit H (QuotientGroup.mk x : G ⧸ J) := by
  ext q
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    obtain rfl : b = x := hb
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val * x, ⟨a.val, a.property, x, rfl, rfl⟩, rfl⟩

def piecesEquiv (H J : Subgroup G) (x : G) :
    pieces H J x ≃ H ⧸ (ConjAct.toConjAct x • J).subgroupOf H := by
  rw [pieces_eq_orbit, ← stabilizer_eq]
  exact MulAction.orbitEquivQuotientStabilizer H _

theorem pieces_finite (H J : Subgroup G) [IsHeckeTriple Δ H J] (x : Δ) :
    (pieces H J x.val).Finite := by
  have := (IsHeckeTriple.commensurable_conjAct_right (H₁ := H) (H₂ := J) x).1
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (piecesEquiv H J x.val).symm)

theorem mem_pieces {x y : G} :
    QuotientGroup.mk y ∈ pieces H J x ↔ ∃ a ∈ H, ∃ b ∈ J, y = a * x * b := by
  rw [pieces_eq_orbit, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, e⟩
    have hb := QuotientGroup.eq.mp
      (show (QuotientGroup.mk (a.val * x) : G ⧸ J) = QuotientGroup.mk y from e)
    exact ⟨a.val, a.property, _, hb, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, (QuotientGroup.mk_mul_of_mem _ hb).symm⟩

theorem mk_eq_iff {x y : Δ} :
    HeckeCoset.mk H J x = HeckeCoset.mk H J y ↔ QuotientGroup.mk y.val ∈ pieces H J x.val := by
  rw [mem_pieces]
  exact (Quotient.eq (r := HeckeCoset.setoid Δ H J)).trans DoubleCoset.rel_iff

def rep (D : HeckeCoset Δ H J) : Δ :=
  Quotient.out (s := HeckeCoset.setoid Δ H J) D

theorem mk_rep (D : HeckeCoset Δ H J) : HeckeCoset.mk H J (rep D) = D :=
  Quotient.out_eq (s := HeckeCoset.setoid Δ H J) D

theorem mk_eq_of_coset_eq {x y : Δ}
    (e : (QuotientGroup.mk x.val : G ⧸ J) = QuotientGroup.mk y.val) :
    HeckeCoset.mk H J x = HeckeCoset.mk H J y := by
  rw [mk_eq_iff, ← e, pieces_eq_orbit]
  exact MulAction.mem_orbit_self _

theorem rep_injective :
    Function.Injective (fun D : HeckeCoset Δ H J => (QuotientGroup.mk (rep D).val : G ⧸ J)) := by
  intro D E e
  exact (mk_rep D).symm.trans ((mk_eq_of_coset_eq e).trans (mk_rep E))

end LFInfra.Hecke

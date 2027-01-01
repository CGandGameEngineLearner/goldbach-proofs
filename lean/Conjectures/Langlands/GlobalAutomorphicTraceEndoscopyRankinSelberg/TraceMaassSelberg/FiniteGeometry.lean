
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Selberg


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A small abelian lattice presented by its element list. -/
structure AbelianList (G : Type) [Group G] where
  elts : Finset G
  one : 1 ∈ elts
  mul : ∀ a ∈ elts, ∀ b ∈ elts, a * b ∈ elts
  inv : ∀ a ∈ elts, a⁻¹ ∈ elts
  ab : ∀ a ∈ elts, ∀ b ∈ elts, a * b = b * a

def orbitEntry (a y : G) : ℤ := if ∃ x : G, x * a * x⁻¹ = y then 1 else 0

def centralCount (a : G) : ℕ := (Finset.univ.filter fun x => x * a = a * x).card

theorem orbital_delta (a y : G) :
    orbitalIntegral (Finsupp.single y 1) a = (orbitEntry a y : ℂ) := by
  unfold orbitalIntegral orbitEntry
  split
  · next h =>
    obtain ⟨x,rfl⟩ := h
    rw [tsum_eq_single (QuotientGroup.mk x)]
    · change Finsupp.single _ (1 : ℂ) (x * a * x⁻¹) = _
      simp
    · intro z hz
      rw [Finsupp.single_apply, ite_eq_right]
      exact fun h => hz (conjugate_injective a h.symm)
  · next h =>
    rw [Int.cast_zero]
    refine Eq.trans (b := ∑' _ : G ⧸ cent a, (0 : ℂ)) ?_ (by simp)
    apply tsum_congr
    intro z
    induction z using QuotientGroup.induction_on with
    | _ x =>
      rw [Finsupp.single_apply, ite_eq_right]
      exact fun he => h ⟨x,he.symm⟩

theorem cent_card (a : G) : Nat.card (cent a) = centralCount a := by
  let e : cent a ≃ {x : G // x * a = a * x} :=
    Equiv.subtypeEquivRight fun _ => Subgroup.mem_centralizer_singleton_iff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

namespace AbelianList
variable (L : AbelianList G)

def lattice : Subgroup G where
  carrier := L.elts
  one_mem' := L.one
  mul_mem' := fun ha hb => L.mul _ ha _ hb
  inv_mem' := L.inv _

omit [Fintype G] [DecidableEq G] in
theorem lattice_card : Nat.card L.lattice = L.elts.card :=
  (Nat.card_coe_set_eq (L.elts : Set G)).trans (Set.ncard_coe_finset _)

def size (a : G) := centralCount a / L.elts.card

def geo (y : G) : ℤ := ∑ a ∈ L.elts, (L.size a : ℤ) * orbitEntry a y

theorem exact_volume (a : L.lattice) : volume L.lattice a = L.size a.val := by
  have hc : L.lattice ≤ cent a.val := fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr (L.ab x hx _ a.property)
  change (L.lattice ⊓ cent a.val).relIndex (cent a.val) = _
  rw [Subgroup.inf_relIndex_right, size, ← cent_card, ← lattice_card]
  apply Nat.eq_div_of_mul_eq_left (Nat.card_pos.ne')
  simpa only [inf_eq_left.mpr hc] using Subgroup.relIndex_mul_card L.lattice (cent a.val)

def classEquiv : L.lattice ≃ Classes L.lattice where
  toFun := Quotient.mk''
  invFun := Quotient.out
  right_inv := Quotient.out_eq'
  left_inv a := by
    let c : Classes L.lattice := Quotient.mk'' a
    obtain ⟨x,h⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' (Quotient.out_eq' c))
    change c.out = a
    change x • a = c.out at h
    rw [← h, ConjAct.smul_def]
    have comm : ConjAct.ofConjAct x * a = a * ConjAct.ofConjAct x :=
      Subtype.ext (L.ab _ (ConjAct.ofConjAct x).property _ a.property)
    rw [comm, mul_inv_cancel_right]

theorem permutation_value [Fintype (G ⧸ L.lattice)] (y : G) :
    LinearMap.trace ℂ _ (translations G (G ⧸ L.lattice) y) = (L.geo y : ℂ) := by
  let f : G →₀ ℂ := Finsupp.single y 1
  have hs : testTrace (translations G (G ⧸ L.lattice)) f =
      LinearMap.trace ℂ _ (translations G (G ⧸ L.lattice) y) := by
    simp [f, trace_expansion]
  rw [← hs, diagonal_trace, geometric_unfolding]
  let : Fintype L.lattice := Fintype.ofFinite _
  rw [← L.classEquiv.tsum_eq, tsum_fintype, geo, Int.cast_sum,
    Finset.sum_subtype L.elts (p := fun x => x ∈ L.lattice) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro a _
  have h : (L.classEquiv a).out = a := L.classEquiv.left_inv a
  rw [h, L.exact_volume, orbital_delta, Int.cast_mul, Int.cast_natCast]

end AbelianList
end LanglandsAutomorphic.TraceMaassSelberg

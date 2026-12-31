
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.SetTheory.Cardinal.Finite

/-! The fibers of H × J → HgJ are torsors for H ∩ gJg⁻¹. -/


noncomputable section
namespace LFInfra.WhittakerBessel.Mackey
open DoubleCoset

variable {G : Type*} [Group G] (H J : Subgroup G)

/-- Intersection with the conjugate, using the preimage by conjugation by g⁻¹. -/
def intersection (g : G) : Subgroup G :=
  H ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom

lemma mem_intersection (g a : G) :
    a ∈ intersection H J g ↔ a ∈ H ∧ g⁻¹ * a * g ∈ J := by
  change a ∈ H ∧ MulAut.conj g⁻¹ a ∈ J ↔ _
  rw [MulAut.conj_apply, inv_inv]

def multiply (g : G) (p : H × J) : doubleCoset g H J :=
  ⟨p.1 * g * p.2, mem_doubleCoset.mpr ⟨_, p.1.prop, _, p.2.prop, rfl⟩⟩

lemma factors {g x : G} (hx : x ∈ doubleCoset g H J) :
    ∃ p : H × J, x = p.1 * g * p.2 := by
  obtain ⟨h, hh, j, hj, he⟩ := mem_doubleCoset.mp hx
  exact ⟨(⟨h, hh⟩, ⟨j, hj⟩), he⟩

variable {H J}

lemma compare_factors {a b : H} {i j : J} {g : G} (e : a * g * i = b * g * j) :
    ((b⁻¹ * a : H) : G) * g = g * ((j * i⁻¹ : J) : G) := by
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  exact e

/-- Choose a base decomposition of x. The coordinate of a second decomposition
is the relative displacement of its left factor. -/
def fiberEquiv (g : G) (x : doubleCoset g H J) :
    {p : H × J // multiply H J g p = x} ≃ intersection H J g := by
  let p := (factors H J x.prop).choose
  have hp : (x : G) = p.1 * g * p.2 := (factors H J x.prop).choose_spec
  let F := {p : H × J // multiply H J g p = x}
  have hx (q : F) : (q.val.1 : G) * g * q.val.2 = (x : G) := congrArg Subtype.val q.prop
  have hin (q : F) : ((p.1⁻¹ * q.val.1 : H) : G) ∈ intersection H J g := by
    refine (mem_intersection H J g _).mpr ⟨(p.1⁻¹ * q.val.1).prop, ?_⟩
    rw [mul_assoc, compare_factors ((hx q).trans hp), inv_mul_cancel_left]
    exact (p.2 * q.val.2⁻¹).prop
  refine Equiv.ofBijective (fun q : F => ⟨_, hin q⟩) ⟨?_, ?_⟩
  · intro q r he
    have h : q.val.1 = r.val.1 := mul_left_cancel
      (show p.1⁻¹ * q.val.1 = p.1⁻¹ * r.val.1 from Subtype.ext (congrArg (fun z : intersection H J g => (z : G)) he))
    have hj := (hx q).trans (hx r).symm
    rw [h] at hj
    exact Subtype.ext (Prod.ext h (Subtype.ext (mul_left_cancel hj)))
  · intro a
    obtain ⟨ha, hj⟩ := (mem_intersection H J g _).mp a.prop
    let b : H := ⟨a, ha⟩
    let j : J := ⟨g⁻¹ * a * g, hj⟩
    have hbg : (b : G) * g = g * j := by
      change (a : G) * g = g * (g⁻¹ * a * g)
      rw [mul_assoc g⁻¹, mul_inv_cancel_left]
    have he : multiply H J g (p.1 * b, j⁻¹ * p.2) = x := by
      apply Subtype.ext
      change ((p.1 * b : H) : G) * g * ((j⁻¹ * p.2 : J) : G) = _
      rw [hp, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        mul_assoc _ (b : G) g, hbg, mul_assoc, mul_assoc, mul_inv_cancel_left, mul_assoc]
    refine ⟨⟨_, he⟩, Subtype.ext ?_⟩
    change ((p.1⁻¹ * (p.1 * b) : H) : G) = (a : G)
    rw [inv_mul_cancel_left]

theorem doubleCoset_card (H J : Subgroup G) (g : G) :
    Nat.card (doubleCoset g H J) * Nat.card (intersection H J g) = Nat.card H * Nat.card J := by
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr (((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight fun x => (fiberEquiv (H := H) (J := J) g x).symm)).trans
    (Equiv.sigmaFiberEquiv (multiply H J g)))

end LFInfra.WhittakerBessel.Mackey


import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.WeilPlaceConjugacy
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Places




noncomputable section
namespace LFInfra.LocalGlobalWild

open FunctionFieldWeilProjection AbsoluteInertia ValuationOrbit IsLocalRing
open WeilGroupDegree FunctionFieldOpenWeil
open scoped Pointwise

variable {k l F E : Type} [Field k] [Field l] [Field F] [Field E]
  [Algebra k F] [Algebra l E] [Algebra F E] [Finite k] [Finite l]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP l p]
  {v : GlobalFunctionFieldPlace k F} {w : GlobalFunctionFieldPlace l E}

omit [Finite k] in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem residue_pow {A : Above v} (g : A.val.decompositionSubgroup F)
    (hg : IsGeometricFrob v A g) (n : ℕ) (z : IsLocalRing.ResidueField A.val) :
    (g ^ n)⁻¹ • z = z ^ (Nat.card v.residueField ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_inv_rev, mul_smul, ih, hg, pow_succ, pow_mul]

namespace Closures
variable (c : Closures F E) (h : Lies v w) (B : Above w)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- A comparison inside the actual absolute group, with no Weil or unramified
hypothesis on an auxiliary representation. -/
theorem difference {n : ℕ} (e : Nat.card w.residueField = Nat.card v.residueField ^ n)
    {b : (weilSubgroup (projection l E p))} (hb : Lifts w B p b) {a : (weilSubgroup (projection k F p))} (ha : Lifts v (c.below h B) p a) :
    c.res b.val * (a.val ^ n)⁻¹ ∈ inertia (c.below h B).val := by
  obtain ⟨s,hs,es⟩ := hb
  obtain ⟨g,hg,eg⟩ := ha
  rw [es,eg]
  refine ⟨c.decomp h B s * (g ^ n)⁻¹,MonoidHom.mem_ker.mpr ?_,rfl⟩
  apply RingEquiv.ext
  intro z
  change (c.decomp h B s * (g ^ n)⁻¹) • z = z
  rw [mul_smul, residue_pow g hg, ← e, ← c.restrict_frob h B s hs, smul_inv_smul]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def Over (c : Closures F E) (h : Lies v w) (B : Above w) (b : (weilSubgroup (projection l E p))) (a t : (weilSubgroup (projection k F p))) (n : ℕ) :=
  t.val = c.res b.val ∧ (t * (a ^ n)⁻¹).val ∈ inertia (c.below h B).val

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- Restriction of a geometric lift belongs to the downstairs Weil group.
Only the finite residue extension determines the exponent. -/
theorem over_unique {n : ℕ} (e : Nat.card w.residueField = Nat.card v.residueField ^ n)
    {b : (weilSubgroup (projection l E p))} (hb : Lifts w B p b) {a : (weilSubgroup (projection k F p))} (ha : Lifts v (c.below h B) p a) :
    ∃! t : (weilSubgroup (projection k F p)), c.Over p h B b a t n := by
  have diff := c.difference p h B e hb ha
  have mem : c.res b.val * (a.val ^ n)⁻¹ ∈ weilSubgroup (projection k F p) :=
    ⟨0,by rw [MonoidHom.mem_ker.mp (inertia_geometric v p _ diff)]; simp⟩
  have aux := (weilSubgroup (projection k F p)).mul_mem mem
    ((weilSubgroup (projection k F p)).pow_mem a.property n)
  rw [inv_mul_cancel_right] at aux
  exact ⟨⟨_,aux⟩,⟨rfl,diff⟩,fun _ ht => Subtype.ext ht.1⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem Over.value {c : Closures F E} {h : Lies v w} {B : Above w}
    {b : (weilSubgroup (projection l E p))} {a t : (weilSubgroup (projection k F p))} {n : ℕ} (ht : c.Over p h B b a t n)
    {Z : Type*} [Group Z] (ρ : (weilSubgroup (projection k F p)) →* Z)
    (hu : ∀ i, i.val ∈ inertia (c.below h B).val → ρ i = 1) :
    ρ t = ρ a ^ n := by
  have := hu _ ht.2
  rwa [map_mul,map_inv,map_pow,mul_inv_eq_one] at this

variable [Algebra (RatFunc k) F] [Algebra (RatFunc l) E]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- The exponent does not depend on the open or on a selected lift.
The same transporter works for every open containing v. -/
theorem on_opens (hf : IsGlobalFunctionField k F) (he : IsGlobalFunctionField l E)
    (A : Above v) (a : (weilSubgroup (projection k F p))) (ha : Lifts v A p a) :
    ∃ n : ℕ, 0 < n ∧ Nat.card w.residueField = Nat.card v.residueField ^ n ∧
      ∃ u : (weilSubgroup (projection k F p)), u.val • A.val = (c.below h B).val ∧
        ∀ b : (weilSubgroup (projection l E p)), Lifts w B p b → ∃ t : (weilSubgroup (projection k F p)), t.val = c.res b.val ∧
          ∀ (U : Set (GlobalFunctionFieldPlace k F)) (hv : v ∈ U),
            restrictW p U t = restrictW p U u * (frobenius v p U hv hf A) ^ n *
              (restrictW p U u)⁻¹ := by
  obtain ⟨n,hn,e⟩ := residueDegree v w h he
  obtain ⟨u,hu⟩ := WeilPlaceConjugacy.weil_move v A (c.below h B) hf p
  refine ⟨n,hn,e,u,hu,fun b hb => ?_⟩
  have hx := WeilPlaceConjugacy.lift_move v A _ p u hu a ha
  obtain ⟨t,ht,_⟩ := c.over_unique p h B e hb hx
  refine ⟨t,ht.1,fun U hv => ?_⟩
  rw [ht.value p (restrictW p U) (restrict_inertia v p U hv _),
    restrict_lift v p hf U hv _ _ hx, frobenius_conj v p hf U hv A _ u hu]
  exact (map_pow (MulAut.conj (restrictW p U u)) _ n).symm

end Closures

variable
  (A : Above v) (a : weilSubgroup (projection k F p)) (ha : Lifts v A p a)
  (c : Closures F E) (h : Lies v w) (B : Above w)
  (u : weilSubgroup (projection k F p)) (hu : u.val • A.val = (c.below h B).val)

/- Restriction and change of prolongation commute in every unramified observation. -/
include ha hu in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem power_read {b : (weilSubgroup (projection l E p))} {x t : (weilSubgroup (projection k F p))} {n : ℕ}
    (hx : Lifts v (c.below h B) p x)
    (ht : c.Over p h B b x t n) {Z : Type*} [Group Z] (ρ : (weilSubgroup (projection k F p)) →* Z)
    (hr : ∀ i, i.val ∈ inertia A.val → ρ i = 1) :
    ρ t = ρ u * ρ a ^ n * (ρ u)⁻¹ := by
  rw [ht.value p ρ (WeilPlaceConjugacy.unram_move v A _ p u hu ρ hr),
    WeilPlaceConjugacy.value_move v A _ p u hu ρ hr a x ha hx]
  exact (map_pow (MulAut.conj (ρ u)) (ρ a) n).symm

include ha in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- The same Weil element works for every upstairs lift, every unramified
observation and every open quotient containing the downstairs place. -/
theorem uniform [Algebra (RatFunc k) F] (hf : IsGlobalFunctionField k F)
    {n : ℕ} (e : Nat.card w.residueField = Nat.card v.residueField ^ n) :
    ∃ u : (weilSubgroup (projection k F p)), u.val • A.val = (c.below h B).val ∧
      ∀ b : (weilSubgroup (projection l E p)), Lifts w B p b → ∃ t : (weilSubgroup (projection k F p)), t.val = c.res b.val ∧
        (∀ {Z : Type*} [Group Z] (ρ : (weilSubgroup (projection k F p)) →* Z),
          (∀ i, i.val ∈ inertia A.val → ρ i = 1) → ρ t = ρ u * ρ a ^ n * (ρ u)⁻¹) ∧
        ∀ (U : Set (GlobalFunctionFieldPlace k F)) (hv : v ∈ U),
          restrictW p U t = restrictW p U u * (frobenius v p U hv hf A) ^ n *
            (restrictW p U u)⁻¹ := by
  obtain ⟨z,hz⟩ := WeilPlaceConjugacy.weil_move v A (c.below h B) hf p
  refine ⟨z,hz,fun b hb => ?_⟩
  have hx := WeilPlaceConjugacy.lift_move v A _ p z hz a ha
  obtain ⟨t,ht,_⟩ := c.over_unique p h B e hb hx
  refine ⟨t,ht.1,fun {_} _ ρ hρ => power_read p A a ha c h B z hz hx ht ρ hρ,fun U hv => ?_⟩
  rw [← restrict_lift v p hf U hv A a ha]
  exact power_read p A a ha c h B z hz hx ht _ (restrict_inertia v p U hv A)

end LFInfra.LocalGlobalWild
end

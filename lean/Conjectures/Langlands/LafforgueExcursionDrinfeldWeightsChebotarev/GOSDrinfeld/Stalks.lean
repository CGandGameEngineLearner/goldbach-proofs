
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Cohomology

/-! # Pushforward on a transitive fibre and the boundary correction

A section of the constant sheaf on a fibre G/I is a function on the
left cosets. With the diagonal action, evaluation at I identifies
the invariants with the I-fixed part of the coefficient space.
-/

noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module Finset
variable {G k V W : Type*} [Group G] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (I : Subgroup G) (ρ : Representation k G V)

def sections : Representation k G ((G ⧸ I) → V) where
  toFun g :=
    { toFun := fun f x => ρ g (f (g⁻¹ • x))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_smul]

theorem fixed_sections (f : (G ⧸ I) → V) :
    f ∈ invariants (sections I ρ) ↔ ∀ g x, f (g • x) = ρ g (f x) := by
  constructor
  · intro hf g x
    have h := congrFun ((mem_invariants _ f).mp hf g) (g • x)
    change ρ g (f (g⁻¹ • g • x)) = f (g • x) at h
    rw [inv_smul_smul] at h
    exact h.symm
  · intro hf g
    funext x
    change ρ g (f (g⁻¹ • x)) = f x
    rw [← hf, smul_inv_smul]

def stalk := invariants (show Representation k I V from ρ.comp I.subtype)

def evalStalk : invariants (sections I ρ) →ₗ[k] stalk I ρ where
  toFun f := ⟨f.val (QuotientGroup.mk 1), fun h => by
    have he := (fixed_sections I ρ f.val).mp f.property h.val (QuotientGroup.mk 1)
    change f.val (QuotientGroup.mk (h.val * 1)) = _ at he
    rw [mul_one, show (QuotientGroup.mk h.val : G ⧸ I) = QuotientGroup.mk 1 from
      (QuotientGroup.eq.mpr (by simp))] at he
    exact he.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spread (v : stalk I ρ) (x : G ⧸ I) : V :=
  Quotient.liftOn' x (fun g => ρ g v.val) (by
    intro g h he
    have hmem : g⁻¹ * h ∈ I := QuotientGroup.leftRel_apply.mp he
    have hv : ρ (g⁻¹ * h) v.val = v.val := v.property ⟨_,hmem⟩
    calc
      _ = ρ g (ρ (g⁻¹ * h) v.val) := by rw [hv]
      _ = _ := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left])

theorem spread_fixed (v : stalk I ρ) : spread I ρ v ∈ invariants (sections I ρ) := by
  rw [fixed_sections]
  intro g x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  change ρ (g*h) v.val = ρ g (ρ h v.val)
  rw [map_mul, mul_apply_eq_comp]

def stalkIso : invariants (sections I ρ) ≃ₗ[k] stalk I ρ :=
  LinearEquiv.ofBijective (evalStalk I ρ) (by
    constructor
    · intro f g e
      have he : f.val (QuotientGroup.mk 1) = g.val (QuotientGroup.mk 1) := congrArg Subtype.val e
      apply Subtype.ext
      funext x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      have hf := (fixed_sections I ρ f.val).mp f.property a (QuotientGroup.mk 1)
      have hg := (fixed_sections I ρ g.val).mp g.property a (QuotientGroup.mk 1)
      rw [he] at hf
      have ha : f.val (QuotientGroup.mk (a*1)) = g.val (QuotientGroup.mk (a*1)) := hf.trans hg.symm
      rwa [mul_one] at ha
    · intro v
      refine ⟨⟨_, spread_fixed I ρ v⟩, Subtype.ext ?_⟩
      change ρ 1 v.val = _
      rw [map_one, one_apply_eq_self])

theorem stalk_exact [Fintype G] [CharZero k]
    (σ : Representation k G W) (f : IntertwiningMap ρ σ) (hf : Function.Surjective f)
    (w : stalk I σ) : ∃ v : stalk I ρ, f v.val = w.val := by
  let f' : IntertwiningMap (show Representation k I V from ρ.comp I.subtype)
      (show Representation k I W from σ.comp I.subtype) :=
    ⟨f.toLinearMap, fun g => f.isIntertwining' g.val⟩
  obtain ⟨v,hv⟩ := fixed_surjective f' hf w
  exact ⟨v, congrArg Subtype.val hv⟩

theorem stalk_dimension :
    finrank k (invariants (sections I ρ)) = fixedRank I ρ :=
  (stalkIso I ρ).finrank_eq

namespace Boundary
variable {S : Type*} [Fintype S] [Fintype G] [CharZero k] [FiniteDimensional k V]
  (B : Boundary G S)

theorem boundary_contribution :
    pair ρ.character B.punctures = ∑ v, (B.degree v : k) *
      finrank k (invariants (sections ((B.localGroup v).level 0) ρ)) := by
  rw [B.trace_defect (fun _ => {0}) B.punctures _ (fun _ _ => rfl) ρ.char_conj,
    B.punctures_mean, char_one, expense, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [stalk_dimension, Tower.charge, sum_singleton, defect_invariants]
  have h := (B.localGroup v).e_ne (k := k)
  rw [← Tower.e, mul_div_cancel_left₀ _ h]
  ring

theorem add_stalks {E O E' O' : Type*}
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup O] [Module k O] [FiniteDimensional k O]
    [AddCommGroup E'] [Module k E'] [FiniteDimensional k E']
    [AddCommGroup O'] [Module k O'] [FiniteDimensional k O']
    (P : Representation k G E) (Q : Representation k G O)
    (Pc : Representation k G E') (Qc : Representation k G O')
    (localization : ∀ g, alt Pc Qc g = alt P Q g - B.punctures g) :
    twistEuler ρ P Q = twistEuler ρ Pc Qc +
      ∑ v, (B.degree v : k) * finrank k (invariants (sections ((B.localGroup v).level 0) ρ)) := by
  rw [equivariant_pushforward, equivariant_pushforward, ← B.boundary_contribution ρ]
  simp only [pair, localization, mul_sub, sum_sub_distrib, sub_add_cancel]

end Boundary
end LanglandsGaloisGeo.GOSDrinfeld

import Blocks
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B)

theorem positive_degree (v : Ramanujan.Place F) : 0 < placeDegree k v := by
  have : Finite (IsLocalRing.ResidueField v.val) := FrobWork.residue_finite F k v
  let := Fintype.ofFinite (IsLocalRing.ResidueField v.val)
  have h : 1 < Nat.card (IsLocalRing.ResidueField v.val) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rw [GRPeriods.residue_card k v] at h
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,pow_zero] at h
  exact (lt_irrefl _ h)

abbrev labelAction : Representation ℂ (absoluteGaloisGroup F) (Fin m → ℂ) :=
  (Units.coeHom _).comp (B.G.subtype.comp s.σ)

theorem restriction_from_blocks {u v : Ramanujan.Place F}
    (a : PlaceLift u) (p : PlaceLift v)
    (hg : UnitRoots (labelAction s (a.toGlobal a.frame.frob)))
    (P : LocalWD p.frame (localDual B p)) (ψ : p.weil × SL →* B.G)
    (h : Completes P ψ)
    (hb : BlockSpectrum (labelAction s) (a.toGlobal a.frame.frob) (placeDegree k u)
      (placeDegree k v) (weilAction (B := localDual B p) ψ p.frame.frob)) : PureZero P := by
  exact (pure_iff_roots P).mpr ⟨ψ,h,block_unit_roots (labelAction s) s.semisimple _ hg _ _
    (positive_degree k u) _ hb⟩

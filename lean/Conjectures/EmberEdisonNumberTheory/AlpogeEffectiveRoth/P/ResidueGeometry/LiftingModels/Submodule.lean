module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LeShift
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {x y z : PrimePowerFiltrationRule W n}

private def triImpl (x y z : PrimePowerFiltrationRule W n) (A D Z : MixedSampleSpace → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hz : Eqv z) {A D Z : MixedSampleSpace → ZMod (p ^ n)} (h : DependsOnIndATheory.LeadInlCarrier A D Z) (hZImpl : IsUniformLocal Z)
include hx hy hz h hZImpl

private theorem triIdentity_8 : triImpl x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (distIdentity_3 h.indA (hx.isCentered A h.indAInProof) (hx.eqv.aevalEqU h.indAInProof) ((hy.eqv.aevalEqU h.indAInProof_2).mono (DependsOnIndATheory.submoduleInjective D Z))
    ((hz.aevalEqU hZImpl).mono (DependsOnIndATheory.submoduleInjective_2 D Z))).2

private theorem triIdentity_10 : triImpl x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triIdentity_8 hx hy hz h hZImpl, boxMidIdentityEq (x A)]
  exact (distIdentity_3 h.indepInProof_8 (hy.isCentered D h.indAInProof_2) (hy.eqv.aevalEqU h.indAInProof_2)
    ((hx.eqv.aevalEqU h.indAInProof).mono (DependsOnIndATheory.submoduleInjective A Z)) ((hz.aevalEqU hZImpl).mono (DependsOnIndATheory.submoduleInjective_2 A Z))).2.symm

private theorem triIdentity_5 {κ : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ x y) :
    triImpl x y z (fun ω => A ω + κ * D ω) D Z = triImpl x y z A D Z := by
  rw [triIdentity_8 hx hy hz h hZImpl, triIdentity_8 hx hy hz (h.left fun c => κ * c.1) hZImpl, s A D h.valuationIdentity_2]

omit [W.IsDense] hx hy hz in
private theorem triIdentity_3 {κ : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ y z) (A' : MixedSampleSpace → ZMod (p ^ n)) :
    triImpl x y z A' (fun ω => D ω + κ * Z ω) Z = triImpl x y z A' D Z := by
  rw [triImpl, triImpl, s D Z (indepIff.2 ⟨h.indAInProof_2, hZImpl, h.valueEqZero_69⟩)]

private theorem triIdentity_9 {κ κ' : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ x y) (s' : IsDenseHjTheory.LeShift κ' y z) :
    triImpl x y z (fun ω => A ω + κ * κ' * Z ω) D Z = triImpl x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : DependsOnIndATheory.LeadInlCarrier (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← triIdentity_3 h hZImpl s', e, triIdentity_5 hx hy hz free hZImpl s, triIdentity_3 h hZImpl s',
    triIdentity_5 hx hy hz h hZImpl (s.mul (-1))]
end Triple

theorem submoduleInProof_185 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ x y)
    (s' : IsDenseHjTheory.LeShift κ' y z) : IsDenseHjTheory.LeShift (κ * κ') x z := fun A Z hAZ => by
  obtain ⟨hA, hZImpl, ind⟩ := indepIff.1 hAZ
  obtain ⟨D, h⟩ := DependsOnIndATheory.qEqZero hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := triIdentity_9 hx hy hz h hZImpl s s'
  rw [triIdentity_10 hx hy hz h hZImpl, triIdentity_10 hx hy hz h' hZImpl] at comm
  have cone := (submoduleMatrixIsClosed (X := W.M.F) (pairVariables A Z)).1
  have hMonoIdentity_7 := (hz.aevalEqU hZImpl).mono (DependsOnIndATheory.submoduleInjective_2 A Z)
  have cancel := (distIdentity_3 h.indepInProof_8 (hy.isCentered D h.indAInProof_2) (hy.eqv.aevalEqU h.indAInProof_2)
    (cone.box _ ((hx.eqv.aevalEqU h'.indAInProof).mono (DependsOnIndATheory.dependsOnGt (fun c => c.1 + κ * κ' * c.2) (pairVariables A Z))) _ hMonoIdentity_7)
    (cone.box _ ((hx.eqv.aevalEqU hA).mono (DependsOnIndATheory.submoduleInjective A Z)) _ hMonoIdentity_7)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end ArithmeticProofFramework.PrimePowerModules.TripleIndATheory

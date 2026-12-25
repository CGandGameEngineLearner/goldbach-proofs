module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.HlSupportedEqSpanSingle
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit

@[expose] public section

open Filter Finsupp
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

def zMod_123 (G : subringInProof_5 p m) : subringInProof_5 p m :=
  G.map (supportEqAlgebraMap p m (2 * · + 1) - supportEqAlgebraMap p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • supportEqAlgebraMap p m (2 * ·))

theorem zModEqBot : zMod_123 (⊥ : subringInProof_5 p m) = ⊥ := by simp [zMod_123]

theorem zModIdentity_130 (G G' : subringInProof_5 p m) : zMod_123 (G ⊔ G') = zMod_123 G ⊔ zMod_123 G' := by
  simp only [zMod_123, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def zMod_33 (y : VectorModPow p m) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  (Finsupp.lapply 0).smulRight (supportEqAlgebraMap p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (supportEqAlgebraMap p m (2 * ·) y)

theorem zModEqAdd_10 (y v : VectorModPow p m) : zMod_33 y v = v 0 • supportEqAlgebraMap p m (2 * · + 1) y + v 1 • supportEqAlgebraMap p m (2 * ·) y := rfl

theorem zModIdentity_184 (y : VectorModPow p m) : (primrecGtUnpair_2 0 0 1 (-1)).map (zMod_33 y) = zMod_123 (aevalIdentity_2 y) := by
  simp only [primrecGtUnpair_2, zMod_123, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [zModEqAdd_10, sub_eq_add_neg]
  · simp [zModEqAdd_10, Nat.cast_smul_eq_nsmul]

theorem zModGt_61 (y : VectorModPow p m) : SubalgebraEndIdemSupportIdentityData (zMod_33 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [zModEqAdd_10] using
      submoduleMapMonoLe (bLeUniv ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [zModEqAdd_10] using
      submoduleMapMonoLe (bLeUniv ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [zModEqAdd_10]

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

namespace SubfieldActSubgroupZModModulesData.submoduleInProof_72

theorem zModGt_49 {G : subringInProof_5 p m} (hG : G.FG) : X.submoduleInProof_72 (fun l => (l % 2 : ℕ)) (zMod_123 G) := by
  have base : X.submoduleInProof_72 (Finsupp.single (0 : ℕ) (1 : ℤ)) (primrecGtUnpair_2 0 0 1 (-1)) :=
    submoduleInProof_207 ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.subringConditionFinsupp_2 (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [zModEqBot] using numberFieldEqOne
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, zModIdentity_130]
    exact (zModIdentity_184 y ▸ base.map (zModGt_61 y)).submoduleEqTop ih

theorem zModGt_62 {w : ℕ → ℤ} {G : subringInProof_5 p m} (h : X.submoduleInProof_72 w G) : X.submoduleInProof_72 (fun l => w (l / 2)) (zMod_123 G) := by
  have g₀ : SubalgebraEndIdemSupportIdentityData (supportEqAlgebraMap p m (2 * ·)) w fun l => w (l / 2) := submoduleInProof_259 fun l => congrArg w (by omega)
  have g₁ : SubalgebraEndIdemSupportIdentityData (supportEqAlgebraMap p m (2 * · + 1)) w fun l => w (l / 2) := submoduleInProof_259 fun l => congrArg w (by omega)
  exact (h.map (g₁.intermediateFieldGt g₀)).submoduleEqTop (h.map (g₀.smul _))

theorem polynomialIdentity_2 {G : subringInProof_5 p m} (h : X.submoduleInProof_72 Nat.cast G) :
    X.submoduleInProof_72 Nat.cast (G.map (supportEqAlgebraMap p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.zModGt_62.add (zModGt_49 h.1)).map (w' := Nat.cast)
    (submoduleInProof_259 (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : supportEqAlgebraMap p m (fun l => l / 2 + l % 2) ∘ₗ supportEqAlgebraMap p m (2 * ·) = LinearMap.id := linearMapIdentity_6 fun l => by omega
  have e₁ : supportEqAlgebraMap p m (fun l => l / 2 + l % 2) ∘ₗ supportEqAlgebraMap p m (2 * · + 1) = supportEqAlgebraMap p m (· + 1) := by
    rw [finsuppLmapDomainCompEq]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [zMod_123, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end SubfieldActSubgroupZModModulesData.submoduleInProof_72
end ArithmeticProofFramework.PrimePowerModules

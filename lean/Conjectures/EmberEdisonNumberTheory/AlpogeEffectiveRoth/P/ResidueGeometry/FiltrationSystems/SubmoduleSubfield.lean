module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.ExistsEtaleChart

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

theorem polynomialIdentityGt {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : IsUniformLocal fun ω α => lowDigits p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (cardEqFintypeCardCardSubtype
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [polynomialIdentityEqZMod (hk _)]
  exact this

theorem addGt_26 (hE : IsUniformLocal fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    IsUniformLocal fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem addMonoidHomEvalAddMonoidHomGt (hE : IsUniformLocal fun ω α => E α ω) (β : σ) : IsUniformLocal fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem pairwiseGtDisjoint {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : mixedRenamingGroup), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, moveVar g (coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) = lowDigits p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := Ultralimits.OfDiscreteFiniteIcoTheory.coordGt_3 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have ackGt_2 := polynomialIdentityGt hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 ackGt_2.1 (ExportDependsOnTheory.bothInProof names ackGt_2)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjointInProof {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (coordIndices q ι d) (coordIndices q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem isUnitOneDFunLike {a : VectorModPow p m} {l : ℕ} (h : a l = 1) : SubgroupZModFinrankIdentityCondition a := by
  refine iffLinearIndependentUniqueIffVal.2 fun e => (isUnitIffZMod (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem submoduleSubfield_16 (y : ZMod (p ^ (m + 1))) : SubgroupZModFinrankIdentityCondition (basisVec 0 + y • basisVec 1 : VectorModPow p m) :=
  isUnitOneDFunLike (l := 0) (by simp)
theorem submoduleSubfield_19 : SubgroupZModFinrankIdentityCondition (basisVec 1 : VectorModPow p m) := isUnitOneDFunLike (l := 1) (by simp)

end ArithmeticProofFramework.PrimePowerModules

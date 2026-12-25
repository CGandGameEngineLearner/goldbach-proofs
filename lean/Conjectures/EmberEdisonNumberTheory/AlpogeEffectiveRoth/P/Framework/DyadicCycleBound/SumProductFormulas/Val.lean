module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.TacticSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  matrixInProof_55 : Type
  [fin : Fintype matrixInProof_55]
  var : matrixInProof_55 → ℕ
  φ : matrixInProof_55 → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.aevalEqZero_2 : Val := ⟨0, Empty, nofun, nofun⟩
def Val.SubringLamCondition (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.matrixInProof_55, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.SrcCompatAevalIffTgtData (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.matrixInProof_55) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.matrixInProof_55, V'.SrcCompatAevalIffTgtData (V.var t) (V.φ t)

section
variable [V : Val]
abbrev NumberFieldFinrankCondition_4 := Fin 3 ⊕ Fin V.a
abbrev MatrixOverCondition := ((Fin 3 → F) → SignType) ⊕ V.matrixInProof_55 × (F → F) × (Fin V.a → F → F)
def MatrixOverCondition.ev (f : MatrixOverCondition) (v : NumberFieldFinrankCondition_4 → F) : submoduleInProof_3 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def submoduleInProof_14 {ι : Type} (s : ℕ) (Φ : (ι → F) → submoduleInProof_3) : Prop :=
  ∃ (A addSubgroupLam : Type) (_ : Fintype A) (_ : Fintype addSubgroupLam) (arg : addSubgroupLam → NumberFieldFinrankCondition_4 → ι ⊕ A) (rel : addSubgroupLam → MatrixOverCondition),
    card A ≤ s ∧ card addSubgroupLam ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def subalgebraInProof_7 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (zMod T → ι → F) → submoduleInProof_3) : Prop :=
  ∃ (A addSubgroupLam : Type) (_ : Fintype A) (_ : Fintype addSubgroupLam) (arg : addSubgroupLam → NumberFieldFinrankCondition_4 → zMod T × (ι ⊕ A)) (rel : addSubgroupLam → MatrixOverCondition),
    card A ≤ s ∧ card addSubgroupLam ≤ s ∧ ∀ x, Θ x = ∑ u : zMod T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def StarCastGtCondition {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (zMod T → ι → F) → submoduleInProof_3) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (zMod T → D ⊕ ι → F) → submoduleInProof_3) (d : I → zMod T → D → F), card D ≤ α ∧ subalgebraInProof_7 s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev ArgCondition {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (zMod T → ι → F) → submoduleInProof_3) : Prop := StarCastGtCondition s α fun _ : Unit => Φ

abbrev submoduleInProof_6 (l : ℕ) := zMod l → F
def submoduleBinaryPolynomial {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  submoduleInProof_14 s fun x : ι × zMod l → F => f fun i p => x (i, p)
end

abbrev SubmoduleValCondition {ι : Type} (s : ℕ) (Φ : (ι → F) → submoduleInProof_3) : Prop := @submoduleInProof_14 Val.aevalEqZero_2 ι s Φ
def submoduleInProof_4 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  SubmoduleValCondition s fun x : ι ⊕ κ → F => adjoinEqTop ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end ArithmeticProofFramework.DyadicCycleBound

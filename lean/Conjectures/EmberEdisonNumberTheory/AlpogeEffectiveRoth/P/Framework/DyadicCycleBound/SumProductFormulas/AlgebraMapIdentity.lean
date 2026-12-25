module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section

lemma trueAndEqIffGt_2 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    existsMatrixFull (fun _ => 1) ν v p = v j := by
  subst h
  simp only [existsMatrixFull, true_and, hν.eq_iff]
  exact sumIdentity_4 j v
lemma valueEqZero_798 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    existsMatrixFull (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [valueEqZero_9 fun e => h ⟨j, e.2⟩, zero_mul]

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev SubfieldExplicitInequalities := 𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10
abbrev submoduleValuationSubring_2 := (Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕ 𝓛.SubfieldExplicitInequalities × Option (Fin 𝓛.b)
abbrev valuationSubringInProof_8 := Option (Fin 𝓛.b) ⊕ 𝓛.submoduleSubmonoidEnd
abbrev matrixSubmoduleValuationSubring := (𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valuationSubringInProof_8

def valuationSubringInProof_36 (rw : 𝓛.submoduleValuationSubring_2 → F) (ad : zMod 𝓛.T) (u : 𝓛.SubfieldExplicitInequalities) : 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.encodeBound_2 (ad, u))
def valuationSubringInProof_63 (c : Fin (𝓛.H + 1)) (rw : 𝓛.submoduleValuationSubring_2 → F) (s : 𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) : 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (valuationLeOne 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def valuationSubringInProof_37 (c : Fin (𝓛.H + 1)) (rw : 𝓛.submoduleValuationSubring_2 → F) (ad : zMod 𝓛.T) (ar : 𝓛.matrixSubmoduleValuationSubring → F) : 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (𝓛.valuationSubringInProof_63 c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.valuationSubringInProof_36 rw ad (.inr u)))
def ClosedAppSubAppData (c : Fin (𝓛.H + 1)) (d : 𝓛.valuationSubringInProof_8 → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = valuationLeOne 𝓛.b c
def NullCondition (c : Fin (𝓛.H + 1)) (d : 𝓛.valuationSubringInProof_8 → F) (n : Option 𝓛.matrixInProof_2) : Prop :=
  (𝓛.ClosedAppSubAppData c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.encodeBound_2 m k
def elimInl_6 (c : Fin (𝓛.H + 1)) (rw : 𝓛.submoduleValuationSubring_2 → F) (d : 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F) (y : 𝓛.Cc → F) : 𝓛.Cc → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (adjoinEqTop (𝓛.ClosedAppSubAppData c (d k.1))) (adjoinEqTop k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end MatrixSubmoduleSrcData

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛)

def algebraMapIdentity_15 (g : zMod 𝓛.T) (k : 𝓛.matrixSubmoduleValuationSubring) : F :=
  existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => 𝓛.valuationSubringInProof_36 (p.submoduleMatrixSubmodule o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma elimInlIffValuationBound {c : Fin (𝓛.H + 1)} {g : zMod 𝓛.T} {d : 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F}
    (h : ∀ i, 𝓛.NullCondition c (d i) (p.submoduleInProof_110 c g i)) (y : 𝓛.Cc → F) :
    (∀ k, y k = 𝓛.elimInl_6 c (p.submoduleMatrixSubmodule g) d y k) ↔ ∀ k, y k = p.valuationBound_20 c g k := by
  have act : ∀ i, (adjoinEqTop (𝓛.ClosedAppSubAppData c (d i)) : F) = p.valuationBound_20 c g (.inr (i, .inl true)) := fun i =>
    propextExactsEq (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.valuationBound_20 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.elimInl_6 c (p.submoduleMatrixSubmodule g) d y k = p.valuationBound_20 c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [MatrixSubmoduleSrcData.elimInl_6, e, valuationBound_20, mulIdentity_11, and_comm]
    · exact act i
    · simp only [MatrixSubmoduleSrcData.elimInl_6, e, valuationBound_20, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.submoduleInProof_110 c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma cIdentity_26 (c : Fin (𝓛.H + 1)) : normedFieldEqNorm (valuationLeOne 𝓛.b c) = c := kIdentity (c.2.trans_le hb)

lemma valuationSubringIff_7 (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) (u : 𝓛.SubfieldExplicitInequalities) :
    𝓛.ClosedAppSubAppData c (𝓛.valuationSubringInProof_36 (p.submoduleMatrixSubmodule g) g u) ↔ p.matrixSubmoduleSubmodule (g, u) = some c := by
  simp only [MatrixSubmoduleSrcData.ClosedAppSubAppData, MatrixSubmoduleSrcData.valuationSubringInProof_36, submoduleMatrixSubmodule, Sum.elim_inl, Sum.elim_inr]
  rcases p.matrixSubmoduleSubmodule (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← cIdentity_26 hb c, ← cIdentity_26 hb c']; exact congrArg normedFieldEqNorm e

variable {p} (ok : p.SubringLamCondition)
include ok

omit hb in
lemma inrEqCenterInvariant (g : zMod 𝓛.T) (q : 𝓛.matrixSubmodule) (t : Fin 𝓛.b) : p.submoduleMatrixSubmodule g (.inr (.inl q, some t)) = p.centerInvariant (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [submoduleMatrixSubmodule, centerInvariant, e]

lemma centerInvariantEqInl (o : zMod 𝓛.T × 𝓛.matrixSubmodule) (c : Fin (𝓛.H + 1)) : normedFieldEqNorm (p.centerInvariant o) = c ↔ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [centerInvariant, e, cIdentity_26 hb, Fin.ext_iff]
lemma matrixSubmoduleLePow (c : Fin (𝓛.H + 1)) : #{o | normedFieldEqNorm (p.centerInvariant o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [centerInvariantEqInl hb ok] using ok.2.2.2.2 c
lemma centerInvariantLtAdd (o : zMod 𝓛.T × 𝓛.matrixSubmodule) : normedFieldEqNorm (p.centerInvariant o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(centerInvariantEqInl hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.InjectiveInlCondition)
include hψ

lemma nullConditionGtInl (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) (a : 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) {S : zMod 𝓛.T × 𝓛.matrixSubmodule → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.centerInvariant o = (g, a) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c) :
    𝓛.NullCondition c (fun k => p.algebraMapIdentity_15 g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.centerInvariant (matrixSubmoduleLePow hb ok) (centerInvariantLtAdd hb ok)).1
  have hitImpl : ∀ o, 𝓛.ψ p.centerInvariant o = (g, a) → (fun k => p.algebraMapIdentity_15 g (a, k)) = 𝓛.valuationSubringInProof_36 (p.submoduleMatrixSubmodule o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => trueAndEqIffGt_2 inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [hitImpl _ e]
    refine ⟨by simpa using (p.valuationSubringIff_7 hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.centerInvariant o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [hitImpl o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.valuationSubringIff_7 hb ..).1 a'⟩⟩ h
    · exact absurd ((valueEqZero_798 _ h').symm.trans a'.1) zero_ne_one

lemma nullConditionValuationSubring (c : Fin (𝓛.H + 1)) (g : zMod 𝓛.T) (i : 𝓛.ValuationSubringValuationCondition) :
    𝓛.NullCondition c (𝓛.valuationSubringInProof_37 c (p.submoduleMatrixSubmodule g) g (p.algebraMapIdentity_15 g) i) (p.submoduleInProof_110 c g i) := by
  rcases i with s | q | r | u
  · simp only [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.ClosedAppSubAppData, MatrixSubmoduleSrcData.valuationSubringInProof_37, MatrixSubmoduleSrcData.valuationSubringInProof_63, submoduleMatrixSubmodule, submoduleInProof_110, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [MatrixSubmoduleSrcData.valuationSubringInProof_37, submoduleInProof_110, Sum.elim_inr, Sum.elim_inl]
    exact nullConditionGtInl hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (centerInvariantEqInl hb ok o c).1
      ((hψ p.centerInvariant (matrixSubmoduleLePow hb ok) (centerInvariantLtAdd hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [MatrixSubmoduleSrcData.valuationSubringInProof_37, submoduleInProof_110, Sum.elim_inr, Sum.elim_inl]
    exact nullConditionGtInl hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.valuationSubringInProof_37, submoduleInProof_110, Sum.elim_inr, p.valuationSubringIff_7 hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound

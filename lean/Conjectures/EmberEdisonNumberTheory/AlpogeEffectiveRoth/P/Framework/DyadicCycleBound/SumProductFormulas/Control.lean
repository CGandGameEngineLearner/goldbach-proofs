module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.GetLeftBind
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ActUse
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.DisjointUnion

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleInProof_23 submoduleInProof_49 subgroupInProof ι κ : Type}

def elimEncodeBound_2 (z : Option 𝓛.matrixInProof_2) : Option 𝓛.submoduleSubmonoidEnd → F := z.elim 0 fun n k => k.elim 1 (𝓛.encodeBound_2 n)
def elimInProof_10 (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (valuationLeOne 𝓛.b c)

lemma injectiveEncodeBound : (𝓛.encodeBound_2).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma injectiveAbsurd : (elimEncodeBound_2 (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (injectiveEncodeBound (funext fun k => congrFun h (some k)))

def submoduleInProof_204 (ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛) : Option submoduleInProof_23 ↪ (Bool ⊕ 𝓛.submoduleSubmonoidEnd → F) where
  toFun o k := k.elim (fun b => cond b (elimEncodeBound_2 (o.map fun o => topInProof_2 (ν o)) none) (inlTop ν o))
    fun k => elimEncodeBound_2 (o.map fun o => topInProof_2 (ν o)) (some k)
  inj' o o' h := Option.map_injective (topInProof_28.comp ν.injective) (injectiveAbsurd (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma submoduleEqZero_9 (ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛) : submoduleInProof_204 ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [valueEqZero_9 (by simp), rfl, rfl]

lemma existsSubmoduleSubgroup [Fintype submoduleInProof_49] [Fintype subgroupInProof] (h : card submoduleInProof_49 ≤ 2 ^ card subgroupInProof) :
    ∃ padicIntDistinct : Option submoduleInProof_49 ↪ (Option subgroupInProof → F), padicIntDistinct none = 0 ∧ ∀ t, padicIntDistinct (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (submoduleInProof_49 ↪ (subgroupInProof → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def inrInlSubgroup_2 {inrInl : Type} (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F) (z : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) :
    inrInl ⊕ subgroupInProof ⊕ Unit → F :=
  Sum.elim (algebraMapInProof (z.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjoinEqTop ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma algebraMapInjective_5 {inrInl : Type} (algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F)) (padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)) :
    (inrInlSubgroup_2 algebraMapInProof padicIntDistinct).Injective := fun z z' h => by
  have h1 := algebraMapInProof.injective (funext fun k => congrFun h (.inl k))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [inrInlSubgroup_2, Sum.elim_inr, iffAIdentity, pIff] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def submoduleInProof_320 (tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (i : ElimInrCondition_2 𝓛) : Option submoduleInProof_49 :=
  (canonicalHeights_9 (fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma submoduleInProof_260 [Fintype submoduleInProof_49] {leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
    {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} (hw : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
    (h : #{s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T) :
    SubmoduleEquivFinInjGetLeftData tg (submoduleInProof_320 tg) := by
  let S := fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, submoduleInProof_320 tg i = some t ↔
      ∃ s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, tg s.1 s.2 = some (.inr (t, true)) ∧ finrankLeMinpoly S s = Fintype.equivFin _ i := fun i t => by
    simp only [submoduleInProof_320, Option.bind_eq_some_iff (f := fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => Option.map _ _), canonicalHeightsIff]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (jIdentity_3 hw b b').1 (jIdentity_3 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : finrankLeMinpoly S (j, s) < card (ElimInrCondition_2 𝓛) := by
      refine (cardLtCardEquivFinLt (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype submoduleInProof_49] [Fintype subgroupInProof] {ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛} {padicIntDistinct : Option submoduleInProof_49 ↪ (Option subgroupInProof → F)} {TwoFamGenSymData : (ι → F) → Prop}
  {leCiSupBddAboveRangeLe : (ι → F) → 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
  {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (ι → F) → (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {equivFinInProof_2 : (ι → F) → ElimInrCondition_2 𝓛 → Option submoduleInProof_49}

lemma powGtElim_3 (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (c0 : padicIntDistinct none = 0) (rk : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 → (Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit → κ)
    (hk : ∀ x, TwoFamGenSymData x → ∀ p k, a x (rk p k) = inrInlSubgroup_2 (submoduleInProof_204 ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1 : card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + card (ElimInrCondition_2 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 10 ^ 5 ≤ q) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof =>
      padicIntDistinct (submoduleInProof_320 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.addGtElim (submoduleInProof_4.submoduleGtAct (J := 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option subgroupInProof) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, inrInlSubgroup_2, Sum.elim_inr, Sum.elim_inl, pIdentity_11, canonicalHeightsIdentity_3, submoduleInProof_320, Equiv.apply_symm_apply]
    cases canonicalHeights_9 (J := 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, TwoFamGenSymData x → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe x) (tg x) (v x)) (ho : ∀ x, TwoFamGenSymData x → SubmoduleEquivFinInjGetLeftData (tg x) (equivFinInProof_2 x))
  (c0 : padicIntDistinct none = 0) (c1 : ∀ t, padicIntDistinct (some t) none = 1) (toPArithmeticAction : ElimInrCondition_2 𝓛 → Option subgroupInProof → κ)
  (hr : ∀ x, TwoFamGenSymData x → ∀ i k, a x (toPArithmeticAction i k) = padicIntDistinct (equivFinInProof_2 x i) k)
include hw ho c0 c1 hr

lemma powGtElim_2 (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (k₀ : κ)
    (rk : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 → (Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit → κ)
    (hk : ∀ x, TwoFamGenSymData x → ∀ p k, a x (rk p k) = inrInlSubgroup_2 (submoduleInProof_204 ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + card (ElimInrCondition_2 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card subgroupInProof + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd =>
      elimEncodeBound_2 ((bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.submoduleFrame_4 (D := 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 ⊕ ElimInrCondition_2 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (toPArithmeticAction i.1 k)) fun _ => y (toPArithmeticAction i.1 none) * adjoinEqTop (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (toPArithmeticAction i.1 none) * elimEncodeBound_2 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .existsArithmeticAbelianHeights _) ?_ ?_ (algebraMapInjective_5 (submoduleInProof_204 ν) padicIntDistinct) (fun x z => elimEncodeBound_2 (z.bind (matrixInProof_57 ν (equivFinInProof_2 x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (equivFinInProof_2 x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.existsArithmeticAbelianHeights _, .const _, .const _, .const _, .existsArithmeticAbelianHeights _, (CompCondition.existsArithmeticAbelianHeights _).map (· * _)]
  · rintro (p | i) k
    exacts [.existsArithmeticAbelianHeights _, (CompCondition.existsArithmeticAbelianHeights _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, inrInlSubgroup_2]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (submoduleEqZero_9 ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, matrixEqTop_3 (ho x hx)]; cases k <;> rfl
    · rcases e : equivFinInProof_2 x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, elimEncodeBound_2]⟩
        rintro (k | k | k) <;> simp [c0, submoduleEqZero_9]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, submoduleEqZero_9]
        · rw [Option.map_some, Option.bind_some, matrixEqInr (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (equivFinIffInr (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma powGtElim_4 (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (k₀ : κ) (submoduleInProof_2 : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 → Option 𝓛.submoduleSubmonoidEnd → κ)
    (hs : ∀ x, TwoFamGenSymData x → ∀ p k, a x (submoduleInProof_2 p k) = elimEncodeBound_2 ((bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.matrixInProof_2 + card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.matrixInProof_2 × Option (Fin 𝓛.b) =>
      elimInProof_10 ((bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.submoduleFrame_4 (D := Option (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.matrixInProof_2) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (toPArithmeticAction (n.1, r.1) none)) fun _ => 1) *
      elimEncodeBound_2 (some n) k)
    (fun y d => d.elim 0 fun p k => y (submoduleInProof_2 p k)) (fun y d => d.elim 0 fun p k => y (submoduleInProof_2 p none) * elimInProof_10 (some p.1.2.1) k)
    ?_ ?_ ?_ injectiveAbsurd (fun x z => elimInProof_10 (z.bind (bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule))
    (fun x n => (submoduleInProof_110 ν (equivFinInProof_2 x) n).map fun _ => n)
    (fun x d => d.bind fun p => (bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (CompCondition.existsArithmeticAbelianHeights _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .existsArithmeticAbelianHeights _]
  · rintro (_ | p) k
    exacts [.const _, (CompCondition.existsArithmeticAbelianHeights _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [submoduleInProof_110, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases equivFinInProof_2 x (g, r.1) <;> simp [c0, c1, elimEncodeBound_2]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2 with _ | n
    · simp [elimEncodeBound_2, elimInProof_10]
    · simp [elimEncodeBound_2, bindMatrixIdentity (ho x hx) (hw x hx) e]
  · rcases e : submoduleInProof_110 ν (equivFinInProof_2 x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := existsSubmodule_4 (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (bindMatrixIffSubmodule_2 (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : submoduleInProof_110 ν (equivFinInProof_2 x) p.1 with _ | z
    · rw [(bindMatrixIffSubmodule (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho toPArithmeticAction hr in
theorem control (hF : submoduleInProof_4 s fun x => elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x))
    (hc : ∀ x, TwoFamGenSymData x → #{p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T)
    (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 100) fun x (y : zMod 𝓛.T × Option _) =>
      y.2.elim 1 ((bindMatrix ν (submoduleInProof_320 (tg x)) (leCiSupBddAboveRangeLe x) (tg x)).submoduleMatrixSubmodule y.1) := by
  have ho := fun x hx => submoduleInProof_260 (hw x hx) (hc x hx)
  have n1 := h1.cardLeN
  have n2Impl := h1.cardLeMul
  have g0Impl := (hF.on (TwoFamGenSymData := TwoFamGenSymData)).addGtElim (g := fun _ (_ : Unit) => 1) (submoduleInProof_4.submoduleGt_11 Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := powGtElim_3 (tg := tg) (ν := ν) (N := 3 * N) (q := q) g0Impl c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := powGtElim_2 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have continuousLinearMapInProof := powGtElim_4 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (continuousLinearMapInProof.proj fun y : zMod 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.disjointUnionImpl (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [ShapeKindData.submoduleMatrixSubmodule, elimEncodeBound_2, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases ShapeKindData.src _ _ _ <;> rfl
  · simp only [ShapeKindData.submoduleMatrixSubmodule, elimInProof_10, Option.elim_some, Sum.elim_inr]
    cases ShapeKindData.matrixSubmoduleSubmodule _ _ <;> rfl

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound

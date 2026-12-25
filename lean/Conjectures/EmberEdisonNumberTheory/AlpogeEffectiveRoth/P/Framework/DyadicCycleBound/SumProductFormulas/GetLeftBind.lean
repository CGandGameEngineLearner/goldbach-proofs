module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant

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
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleInProof_23 submoduleInProof_49 : Type}

abbrev subalgebraInProof (𝓛 : MatrixSubmoduleSrcData) := zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10)
abbrev ElimInrCondition_2 (𝓛 : MatrixSubmoduleSrcData) := zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition

structure SubmoduleEquivFinInjGetLeftData {matrixSubmodule_2 submoduleInProof_25 I : Type} (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (equivFinInProof_2 : I → Option submoduleInProof_49) : Prop where
  inj : ∀ i i' t, equivFinInProof_2 i = some t → equivFinInProof_2 i' = some t → i = i'
  used : ∀ t, (∃ i, equivFinInProof_2 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛) (equivFinInProof_2 : ElimInrCondition_2 𝓛 → Option submoduleInProof_49)
def submoduleInProof_110 (n : 𝓛.matrixInProof_2) : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (equivFinInProof_2 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def matrixInProof_57 (z : submoduleInProof_23 ⊕ submoduleInProof_49 × Bool) : Option 𝓛.matrixInProof_2 :=
  if h : ∃ n, submoduleInProof_110 ν equivFinInProof_2 n = some z then some h.choose else none
def bindMatrix (leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F) (tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) : ShapeKindData 𝓛 :=
  ⟨leCiSupBddAboveRangeLe, fun j s => (tg j s).bind (matrixInProof_57 ν equivFinInProof_2)⟩
def inlTop (o : Option submoduleInProof_23) : F := adjoinEqTop (∃ w : zMod 𝓛.T × 𝓛.matrixSubmodule, o = some (ν.symm (w.1, .inl w.2)))
def topInProof_2 (o : subalgebraInProof 𝓛) : 𝓛.matrixInProof_2 := (o.1, o.2.map id .inr)

lemma submoduleEqInl_2 (o : submoduleInProof_23) : submoduleInProof_110 ν equivFinInProof_2 (topInProof_2 (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [submoduleInProof_110, topInProof_2]
lemma topInProof_28 : (topInProof_2 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [topInProof_2]

variable {ν equivFinInProof_2} {leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)} (ho : SubmoduleEquivFinInjGetLeftData tg equivFinInProof_2)
include ho

lemma nIdentity_27 {n n' z} (h : submoduleInProof_110 ν equivFinInProof_2 n = some z) (h' : submoduleInProof_110 ν equivFinInProof_2 n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : submoduleInProof_110 ν equivFinInProof_2 n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [submoduleInProof_110, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : equivFinInProof_2 (g, r) with _ | t <;> rcases e' : equivFinInProof_2 (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma matrixIffSubmodule {z n} : matrixInProof_57 ν equivFinInProof_2 z = some n ↔ submoduleInProof_110 ν equivFinInProof_2 n = some z := by
  unfold matrixInProof_57
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (nIdentity_27 ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma bindMatrixIffSubmodule_2 {j s n} : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ submoduleInProof_110 ν equivFinInProof_2 n = some z := by
  simp only [bindMatrix, Option.bind_eq_some_iff, matrixIffSubmodule ho]

lemma matrixEqTop_3 (o : submoduleInProof_23) : matrixInProof_57 ν equivFinInProof_2 (.inl o) = some (topInProof_2 (ν o)) := (matrixIffSubmodule ho).2 (submoduleEqInl_2 ..)
lemma matrixEqInr {i t} (h : equivFinInProof_2 i = some t) (b) :
    matrixInProof_57 ν equivFinInProof_2 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (matrixIffSubmodule ho).2 (by simp [submoduleInProof_110, h])

variable [Fintype submoduleInProof_49] {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} (hw : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
include hw

omit ho in
lemma jIdentity_3 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma equivFinIffInr (t b) : (∃ i, equivFinInProof_2 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma existsSubmodule_4 {n z} (h : submoduleInProof_110 ν equivFinInProof_2 n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (equivFinIffInr ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [submoduleInProof_110] at h
    exact ⟨_, h.1⟩

lemma bindMatrixIdentity {j s n} (h : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some n) :
    (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = some j.2.1 := by
  have e : ∃ p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (bindMatrixIffSubmodule_2 ho).1 h
  obtain ⟨z', a', b'⟩ := (bindMatrixIffSubmodule_2 ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [ShapeKindData.matrixSubmoduleSubmodule, dite_eq_left e, (jIdentity_3 hw a a').1]

lemma bindMatrixIffSubmodule {n} : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = none ↔ submoduleInProof_110 ν equivFinInProof_2 n = none := by
  rcases e : submoduleInProof_110 ν equivFinInProof_2 n with _ | z
  · simp [ShapeKindData.matrixSubmoduleSubmodule, bindMatrixIffSubmodule_2 ho, e]
  · obtain ⟨j, s, h⟩ := existsSubmodule_4 ho hw e
    simp [bindMatrixIdentity ho hw ((bindMatrixIffSubmodule_2 ho).2 ⟨z, h, e⟩)]

lemma submoduleIdentity_122 {n c} (h : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = submoduleInProof_110 ν equivFinInProof_2 n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (bindMatrixIffSubmodule (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := existsSubmodule_4 ho hw e
  exact ⟨j, s, Option.some.inj ((bindMatrixIdentity ho hw ((bindMatrixIffSubmodule_2 ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma inlTopLePow : ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.matrixSubmodule_2)]
  have k : ∀ p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, ∃ w : Option (zMod 𝓛.T × 𝓛.matrixSubmodule), inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := pIff.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (jIdentity_3 hw b b').1 (jIdentity_3 hw b b').2

lemma bindMatrixLeInlTop (c) : #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule (o.1, .inl o.2) = some c} ≤
    ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (zMod 𝓛.T × 𝓛.TwoNegCondition) × 𝓛.submoduleInProof_25 | inlTop ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := zMod 𝓛.T × 𝓛.TwoNegCondition)]
  rw [e, ← card_image_of_injective _ (f := fun o : zMod 𝓛.T × 𝓛.matrixSubmodule =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := submoduleIdentity_122 ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact pIff.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma bindMatrixEquivFin (h4 : card 𝓛.submoduleInProof_25 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.submoduleInProof_25) :
    (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).SubringLamCondition := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (bindMatrixIffSubmodule_2 ho).1 h
    obtain ⟨z', a', b'⟩ := (bindMatrixIffSubmodule_2 ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact jIdentity_3 hw a a'
  · simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  · simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  · simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  · refine (bindMatrixLeInlTop ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := inlTopLePow (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma bindMatrixIdentity_2 (w : subalgebraInProof 𝓛 → submoduleInProof_6 (𝓛.l + 1)) : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, equivFinInProof_2 i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (equivFinIffInr ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (equivFinIffInr ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : ElimInrCondition_2 𝓛, (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule (i.1, .inr (.inl (i.2, false))) = none ↔ equivFinInProof_2 i = none :=
    fun i => by simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  rw [hw.2.2, ShapeKindData.val]
  simp only [un, cn]
  refine (sumIdentity_68 (fun y i => (equivFinInProof_2 i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [bindMatrix]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, matrixEqTop_3 ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (equivFinIffInr ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, matrixEqInr ho hi]
      simp [hi]
  · by_cases q : ∃ i, equivFinInProof_2 i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, equivFinInProof_2 i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : equivFinInProof_2 i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, equivFinInProof_2 i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound

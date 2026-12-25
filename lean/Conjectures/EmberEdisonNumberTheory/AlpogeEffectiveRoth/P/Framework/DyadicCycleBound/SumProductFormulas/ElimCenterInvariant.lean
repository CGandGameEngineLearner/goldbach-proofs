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
set_option linter.unusedVariables false
noncomputable section

lemma iffStatementEqProofTypeNeNoneIff {J N T V : Type} (nm : J → Option N) (natDegreeEqQ : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {toPArithmeticAction : J → F} {tg : J → T} {polynomialMvPolynomial_3 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → toPArithmeticAction i = adjoinEqTop (natDegreeEqQ i))
    (eqnCutSubIff : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (natDegreeEqQ i ↔ natDegreeEqQ k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (natDegreeEqQ k ↔ ¬ natDegreeEqQ i))
    (hvalImpl : ∀ i n, nm i = some n → ¬ natDegreeEqQ i → polynomialMvPolynomial_3 i = val n) :
    InlIdentityInlCondition ac toPArithmeticAction tg polynomialMvPolynomial_3 ↔ ∀ i n, nm i = some n → natDegreeEqQ i → polynomialMvPolynomial_3 i = val n := by
  have statement_eq_proof_type : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [eqnCutSubIff i n hi, eqnCutSubIff k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, evalFderiv, e, r, v, -⟩ := h i (act i n hi)
    have hj := statement_eq_proof_type i j n hi evalFderiv e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (hvalImpl j n hj fun valuationEqMatrix => r (propextExactsEq (iff_of_true li valuationEqMatrix)))
  · intro h i algebraicIndependentElim
    have all : ∀ k n, nm k = some n → polynomialMvPolynomial_3 k = val n := fun k n hk => by
      by_cases prodEqZero : natDegreeEqQ k
      exacts [h k n hk prodEqZero, hvalImpl k n hk prodEqZero]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 algebraicIndependentElim)
    obtain ⟨j, hj, valuationEqMatrix⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [eqnCutSubIff i n hi, eqnCutSubIff j n hj], ?_, by rw [all i n hi, all j n hj], fun k ackBound_6 e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : natDegreeEqQ i <;> simp [valuationEqMatrix, li]
    · have hk := statement_eq_proof_type i k n hi ackBound_6 e
      by_cases prodEqZero : natDegreeEqQ k ↔ natDegreeEqQ i
      · exact .inl (huniq k i n hk hi prodEqZero)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma trueAndEqIffGt {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    existsMatrixFull (fun _ => 1) ν v (ν j) = v j := by
  simp only [existsMatrixFull, true_and, hν.eq_iff, sumIdentity_4]

lemma MatrixSubmoduleSrcData.injectiveInProof_28 (𝓛 : MatrixSubmoduleSrcData) : 𝓛.encodeBound_2.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛}

lemma srcIff_2 (hp : p.SubringLamCondition) {n : 𝓛.matrixInProof_2} {c : Fin (𝓛.H + 1)} :
    p.matrixSubmoduleSubmodule n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold matrixSubmoduleSubmodule
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma centerInvariantIffInl (hp : p.SubringLamCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : zMod 𝓛.T × 𝓛.matrixSubmodule) (c : Fin (𝓛.H + 1)) :
    normedFieldEqNorm (p.centerInvariant o) = c ↔ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [centerInvariant, hd, Option.elim_some, kIdentity (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure InjCenterInvariantInjectiveIsLeft (p : ShapeKindData 𝓛) : Prop where
  inj : (𝓛.ψ p.centerInvariant).Injective
  cell : ∀ o g q, 𝓛.ψ p.centerInvariant o = (g, .inl q) → p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some q.1

lemma centerInvariantNeNoneIffExists (hp : p.SubringLamCondition) (hψ : 𝓛.InjectiveInlCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.InjCenterInvariantInjectiveIsLeft := by
  obtain ⟨h1, h2⟩ := hψ p.centerInvariant (fun c => by simpa only [centerInvariantIffInl hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(centerInvariantIffInl hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (centerInvariantIffInl hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : zMod 𝓛.T} {n : 𝓛.matrixInProof_2}

lemma inlEqSrc {s : 𝓛.TwoNegCondition × 𝓛.submoduleInProof_25} : p.submoduleInProof_110 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma inrIffCenterInvariant_2 (hψ : p.InjCenterInvariantInjectiveIsLeft) {q : Fin 𝓛.π} : p.submoduleInProof_110 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [submoduleInProof_110, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma inrIffCenterInvariant (hψ : p.InjCenterInvariantInjectiveIsLeft) {r : Fin 𝓛.ratFuncSubmodule} : p.submoduleInProof_110 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inr r) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [submoduleInProof_110, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma inrIff_5 {u : Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10} : p.submoduleInProof_110 c g (.inr (.inr (.inr u))) = some n ↔
    p.matrixSubmoduleSubmodule (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [submoduleInProof_110, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def elimCenterInvariant (p : ShapeKindData 𝓛) (n : 𝓛.matrixInProof_2) : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition :=
  n.2.elim (fun q => ((𝓛.ψ p.centerInvariant (n.1, q)).1, .inr ((𝓛.ψ p.centerInvariant (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma notIsLeft : ¬ (p.elimCenterInvariant n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [elimCenterInvariant]

lemma iffCell (hψ : p.InjCenterInvariantInjectiveIsLeft) {i : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition} (hi : ¬ i.2.isLeft) :
    p.submoduleInProof_110 c i.1 i.2 = some n ↔ i = p.elimCenterInvariant n ∧ p.matrixSubmoduleSubmodule n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (inrIffCenterInvariant_2 hψ).1 h
      exact ⟨by simp [elimCenterInvariant, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (inrIffCenterInvariant hψ).1 h
      exact ⟨by simp [elimCenterInvariant, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := inrIff_5.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.centerInvariant (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [elimCenterInvariant, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (inrIffCenterInvariant_2 hψ).2 ⟨_, ho, rfl⟩
      · exact (inrIffCenterInvariant hψ).2 ⟨_, ho, hc, rfl⟩
    · exact inrIff_5.2 ⟨hc, rfl⟩

lemma iEqK (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (i k : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition) (hi : p.submoduleInProof_110 c i.1 i.2 = some n)
    (hk : p.submoduleInProof_110 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((iffCell hψ li).1 hi).1.trans ((iffCell hψ (mt e.2 li)).1 hk).1.symm

lemma isLeftIdentity_2 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (i : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition) (hi : p.submoduleInProof_110 c i.1 i.2 = some n) :
    ∃ k : zMod 𝓛.T × 𝓛.ValuationSubringValuationCondition, p.submoduleInProof_110 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.elimCenterInvariant n, (iffCell hψ notIsLeft).2 ⟨rfl, (srcIff_2 hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false notIsLeft (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (srcIff_2 hp).1 ((iffCell hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound

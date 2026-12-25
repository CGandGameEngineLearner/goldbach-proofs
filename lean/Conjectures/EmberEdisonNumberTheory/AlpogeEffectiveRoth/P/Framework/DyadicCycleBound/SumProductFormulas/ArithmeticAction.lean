module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ArgsOps

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)

lemma oneIdentity_169 {cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → submoduleInProof_6 l) : toExtInProof_2 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma elimIdentity_65 (Λ : Type) (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) :
    ∃ (cardFactorial_24 : Fin cardFactorial → F) (sh : Fin (a + 1) × Fin l → F) (analyticAtGtPolynomial : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.RelativeInequalityAt Λ f → ∀ w, f w = toExtInProof_2 e cd cardFactorial_24 sh fun r => (analyticAtGtPolynomial r).elim 0 w := by
  by_cases h : 𝓜.RelativeInequalityAt Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [toExtInProof_2, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def cardFactorial_11 {Λ : Type} (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Fin cardFactorial → F := (elimIdentity_65 e cd Λ f).choose
def elimIdentityInjective_2 {Λ : Type} (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Fin (a + 1) × Fin l → F := (elimIdentity_65 e cd Λ f).choose_spec.choose
def elimIdentityInjective {Λ : Type} (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Fin (a + 1) → Option Λ :=
  (elimIdentity_65 e cd Λ f).choose_spec.choose_spec.choose
lemma cardFactorialIdentity_3 {Λ : Type} {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (hc : cd.Injective) (h : 𝓜.RelativeInequalityAt Λ f) (w : Λ → submoduleInProof_6 l) :
    f w = toExtInProof_2 e cd (cardFactorial_11 e cd f) (elimIdentityInjective_2 e cd f) fun r => (elimIdentityInjective e cd f r).elim 0 w :=
  (elimIdentity_65 e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → submoduleInProof_6 l) → submoduleInProof_3)

def integrableOnGtNorm : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def arithmeticActionImpl (b : Bool) (j : C ⊕ Λ) : Prop := cond b (integrableOnGtNorm st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def subtypeEqA (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (elimIdentityInjective e cd (op c) r).map st = some none then none else elimIdentityInjective e cd (op c) r) some
def cardFactorial_9 (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : CoeffConstantZeroCondition cardFactorial l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => cardFactorial_11 e cd (op c)) 0) (Sum.elim (j.elim (fun c => elimIdentityInjective_2 e cd (op c)) 0)
    fun p => cn (subtypeEqA e cd st op j p.1) p.2)

lemma elimInlArithmeticActionNe {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : arithmeticActionImpl st op b j) (r : Fin (a + 1)) :
    subtypeEqA e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [subtypeEqA, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [arithmeticActionImpl, integrableOnGtNorm, hi] at hj

lemma cardFactorialIdentity_2 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.RelativeInequalityAt Λ (op c)) {w : Λ → submoduleInProof_6 l}
    (hw : ∀ i, st i = none → w i = 0) :
    toExtInProof_2 e cd (fun k => cardFactorial_9 e cd st op cn (.inl c) (.inl k)) (fun k => cardFactorial_9 e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (subtypeEqA e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [cardFactorialIdentity_3 e cd hc h]
  refine congrArg (toExtInProof_2 e cd _ _) (funext fun r => ?_)
  simp only [subtypeEqA, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {matrixSubmoduleZMod_3 subInProof_46 : Type} [Fintype matrixSubmoduleZMod_3] [Fintype subInProof_46] (siImpl : matrixSubmoduleZMod_3 → Option (C ⊕ Λ)) (topIdentity_2 : subInProof_46 → Option (C ⊕ Λ))

def elimBind : matrixSubmoduleZMod_3 × Fin (a + 1) ⊕ subInProof_46 → Option Λ :=
  Sum.elim (fun j => (siImpl j.1).bind (subtypeEqA e cd st op · j.2)) fun s => (topIdentity_2 s).bind (subtypeEqA e cd st op · 0)

lemma elimBindIff (hi : ∀ j, arithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j) (ho : ∀ j, arithmeticActionImpl st op true j ↔ ∃ s, topIdentity_2 s = some j)
    (i : Λ) : (∀ j, elimBind e cd st op siImpl topIdentity_2 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [elimBind, hs, subtypeEqA])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact elimInlArithmeticActionNe e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact elimInlArithmeticActionNe e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma elimEqProd_4 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op c)) (hi : ∀ j, arithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j)
    (hu : ∀ s s' j, siImpl s = some j → siImpl s' = some j → s = s') {w : Λ → submoduleInProof_6 l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, toExtInProof_2 e cd (fun k => (siImpl s).elim 0 (cardFactorial_9 e cd st op cn) (.inl k))
      (fun k => (siImpl s).elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inl k)))
      (fun r => (elimBind e cd st op siImpl topIdentity_2 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((elimEqProd_2 siImpl (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [elimBind, Sum.elim_inl]
    rcases hs : siImpl s with _ | c | i
    · exact oneIdentity_169 e h0 _ _
    · exact cardFactorialIdentity_2 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact oneIdentity_169 e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma bindIdentity_3 (ho : ∀ j, arithmeticActionImpl st op true j ↔ ∃ s, topIdentity_2 s = some j) (x : T → submoduleInProof_6 l) (w : Λ → submoduleInProof_6 l) :
    (∀ i, IsSaturatedImpl x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((topIdentity_2 s).bind (integrableOnGtNorm st)).elim 0 x = (elimBind e cd st op siImpl topIdentity_2 (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, IsSaturatedImpl] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : topIdentity_2 s with _ | c | i
    · simp [elimBind, hs]
    · simpa [arithmeticActionImpl, integrableOnGtNorm] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [arithmeticActionImpl, integrableOnGtNorm, IsSaturatedImpl, elimBind, subtypeEqA]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [arithmeticActionImpl, integrableOnGtNorm, d])
      simpa [elimBind, hs, integrableOnGtNorm, d, subtypeEqA, IsSaturatedImpl, eq_comm] using H.2 s

lemma subringEqIsSaturated [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hcnImpl : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op c))
    (hi : ∀ j, arithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j) (ho : ∀ j, arithmeticActionImpl st op true j ↔ ∃ s, topIdentity_2 s = some j)
    (hu : ∀ s s' j, siImpl s = some j → siImpl s' = some j → s = s') (x : T → submoduleInProof_6 l) :
    subringInProof_10 e cd (fun s => (siImpl s).elim 0 (cardFactorial_9 e cd st op cn))
      (fun s k => (topIdentity_2 s).elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((topIdentity_2 s).bind (integrableOnGtNorm st)).elim 0 x) =
      ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (subtypeEqA e cd st op · r)) := by
    rintro (_ | _) _
    · exact hcnImpl.symm
    · rfl
  have e2 : Sum.elim (fun (j : matrixSubmoduleZMod_3 × _) k => (siImpl j.1).elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (topIdentity_2 s).elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (elimBind e cd st op siImpl topIdentity_2 j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [subringInProof_10, e2]
  simp only [elimIdentity_26 hcnImpl, elimBindIff e cd st op siImpl topIdentity_2 hi ho]
  simp only [bindIdentity_3 e cd st op siImpl topIdentity_2 ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sumIdentity_68 (fun w j => (elimBind e cd st op siImpl topIdentity_2 (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, elimEqProd_4 e cd st op siImpl topIdentity_2 hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [elimBind, hs, subtypeEqA] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData

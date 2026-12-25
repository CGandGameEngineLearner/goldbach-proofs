module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : MeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem leAntisymmLeIInfEq {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def lengthInProof (A B : ℕ → M.toSubmoduleSystem.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubmoduleSystem.Sub ι}

theorem valueEqZero_527 (h : ∀ q, ∃ q', A q' ≤ B q) : lengthInProof M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel_eq_zero_of_le hq).le)

theorem keyFinBoundEq {A' B' : ℕ → M.toSubmoduleSystem.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : lengthInProof M A B = lengthInProof M A' B' :=
  iSup_congr fun q => leAntisymmLeIInfEq (fun _ _ h => M.relBound_3 (hA h) _)
    (fun _ _ h => M.relBound_3 (hA' h) _) q (h q)

theorem addBound_346 (A B C : ℕ → M.toSubmoduleSystem.Sub ι) : lengthInProof M A C ≤ lengthInProof M A B + lengthInProof M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.relBound_2 _ _ _)

theorem addIdentity_181 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : lengthInProof M A C = lengthInProof M A B + lengthInProof M B C := by
  refine le_antisymm (addBound_346 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.relBound _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.relBound _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.relBound_3 (hA (le_max_right q n)) _))
  rw [← M.relIdentity (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_inf]
  exact add_le_add (M.relBound_3 le_sup_left _)
    (M.relBound_3 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toSubmoduleSystem.Sub Unit} (hP : Antitone P)

theorem towGt : SubmoduleSystemRelSubRelMapData_2 (linearIndependentEqInl hP) fun S T => lengthInProof M (tow hP S) (tow hP T) where
  relEqZero h := valueEqZero_527 fun q => ⟨q, towBound hP h q⟩
  hRelIdentity S T := keyFinBoundEq (towInProof hP S).anti (towInProof hP S).anti fun q q' h => by
    rw [towIdentity_3]
    exact M.relIdentity_3 (by rw [← inf_assoc, inf_eq_left.2 ((towInProof hP S).anti h)])
  rel_add {_ _ S T U} h h' := addIdentity_181 (towInProof hP S).anti (towInProof hP T).anti (towInProof hP U).anti
    (towBound hP h) (towBound hP h')
  rel_map t S T := keyFinBoundEq (towInProof hP _).anti (towInProof hP S).anti fun q q' h => by
    rw [towIdentity_4, towIdentity_2, sup_comm, M.relIdentity_9 ((towInProof hP T).anti h), M.relIdentity_6]

variable (M P) in
structure InlCondition where
  N : CompleteMeasuredSubmoduleSystem.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toSubmoduleSystem.Sub ι) → N.toSubmoduleSystem.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = lengthInProof M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSubmoduleSystem.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, SubAntiAntitoneTowData P A → SubAntiAntitoneTowData P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toSubmoduleSystem.Sub κ}, SubAntiAntitoneTowData P B →
    lim (fun q => (B q).comap t) = (lim B).comap t

open Classical in
def mk' (A : ℕ → M.toSubmoduleSystem.Sub ι) : (linearIndependentEqInl hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem isLocalizationEqAeval (hA : Antitone A) : (mk' hP A).1 = submoduleInProof_217 P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem idealBound_2 : Nonempty (InlCondition M P) := by
  obtain ⟨N, φ, hφ⟩ := (MeasuredSubmoduleSystem.subringLinearMap _ _ (towGt hP)).algebraicIndependentLeCard
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (keyFinBoundEq (towInProof hP _).anti hA fun q q' h => ?_)
    rw [towIdentity hP (isLocalizationEqAeval hP hA).symm, towIdentity hP (isLocalizationEqAeval hP hB).symm, sup_comm,
      M.relIdentity_9 ((spanBound_2 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.appEqBot]
    exact congrArg _ (Subtype.ext ((isLocalizationEqAeval hP antitone_const).trans (submoduleEqBot P)))
  · intro ι _ A B hA hB
    rw [← φ.appIdentity_3]
    refine congrArg _ (Subtype.ext ?_)
    rw [subMatrixEq_2, isLocalizationEqAeval hP hA, isLocalizationEqAeval hP hB, ← submoduleIdentity_72]
    exact isLocalizationEqAeval hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.app_map]
    refine congrArg _ (Subtype.ext ?_)
    rw [arithmeticActionIdentity_14, isLocalizationEqAeval hP hA, isLocalizationEqAeval hP fun _ _ h => monoIdentity t (hA h), submoduleIdentity_63]
  · intro ι _ A B hA hB
    rw [← φ.appIdentity]
    refine congrArg _ (Subtype.ext ?_)
    rw [subMatrixEq, isLocalizationEqAeval hP hA.anti, isLocalizationEqAeval hP hB.anti, isLocalizationEqAeval hP (hA.degreeOfLeN hB).anti, submoduleIdentity_62 hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.app_comap]
    refine congrArg _ (Subtype.ext ?_)
    rw [comapSubmoduleEqComap, isLocalizationEqAeval hP hB.anti, isLocalizationEqAeval hP (hB.comapSubmodule t).anti, submoduleIdentity_56 t hB]

namespace InlCondition
variable (r : InlCondition M P)

theorem limBound (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendstoGtRel_5 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.relBound_3 (hA h) _

theorem limBound_2 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (valueEqZero_527 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.limBound_2 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem limIdentity_9 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.limBound_2 hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.limBound_2 hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem limIdentity_3 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.limBound_2 (supLeSupSpanBoundGt hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (supLeSupSpanBoundGt hP hA).anti fun _ => le_sup_left)
end InlCondition

end ArithmeticProofFramework.DepCondition

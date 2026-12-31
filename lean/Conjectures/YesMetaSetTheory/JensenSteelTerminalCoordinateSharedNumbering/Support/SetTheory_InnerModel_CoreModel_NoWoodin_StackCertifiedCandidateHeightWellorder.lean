import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCofinalIndexChoice

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

private set_predicate Js_candidate_height_strict_d / js_candidate_height_strict_m
    (C B ν indexGraph r s) in M :=
  ⟪∃ X ∈ B, ∃ η ∈ B, ∃ P ∈ B, ∃ A ∈ B, ∃ q ∈ B,
      kpair0_sat_l(q, P, A) ∧ rd_triple0_sat_l(r, X, η, q) ∧
    ∃ Y ∈ B, ∃ ζ ∈ B, ∃ Q ∈ B, ∃ E ∈ B, ∃ t ∈ B,
      kpair0_sat_l(t, Q, E) ∧ rd_triple0_sat_l(s, Y, ζ, t) ∧
    ∃ i ∈ ν, ∃ j ∈ ν,
      rd_entry0_sat_l(r, i, indexGraph) ∧ rd_entry0_sat_l(s, j, indexGraph) ∧
      (η ∈ ζ ∨ (η = ζ ∧ i ∈ j))⟫

private theoremₛ js_candidate_height_strict_delta_l {n}
    (C B ν indexGraph r s : Term n) :
    (js_candidate_height_strict_m C B ν indexGraph r s).IsDelta0 := by
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) ?_)
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) ?_)
  refine .existsMem _ ?_
  refine .existsMem _ ?_
  refine .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) ?_)
  exact .disj (.mem ..) (.conj (.atom _ _ _) (.mem ..))

private noncomputable def js_candidate_height_strict_schema : Delta0BinarySchema 4 where
  code := closedₛ js_candidate_height_strict_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  delta0 := deltaₛ js_candidate_height_strict_delta_l ..

private theoremₛ js_candidate_height_strict_denote_l
    (h : M.Models KP) (C B ν indexGraph r s : M.Domain) :
    js_candidate_height_strict_schema.toBinarySchema.denote
      (⟨Fin.cases C (Fin.cases B (Fin.cases ν (fun _ => indexGraph))), fun _ => C⟩ : Env M 4) r s ↔
      Js_candidate_height_strict_d C B ν indexGraph r s := by
  unfold js_candidate_height_strict_schema
  exact readₛ js_candidate_height_strict_sat_l h.1 ..

private set_predicate Js_candidate_height_le_d / js_candidate_height_le_m
    (C W r s) in M :=
  ⟪r = s ∨ rd_entry0_sat_l(r, s, W)⟫

private theoremₛ js_candidate_height_le_delta_l {n} (C W r s : Term n) :
    (js_candidate_height_le_m C W r s).IsDelta0 := by
  exact .disj (.atom _ _ _) (rd_entry0_delta_l ..)

private noncomputable def js_candidate_height_le_schema : Delta0BinarySchema 2 where
  code := closedₛ js_candidate_height_le_m (.bound 2) (.bound 3) (.bound 1) .newest
  delta0 := deltaₛ js_candidate_height_le_delta_l ..

private def js_candidate_height_le_env (C W : M.Domain) : Env M 2 :=
  ⟨Fin.cases C (fun _ => W), fun _ => C⟩

private theoremₛ js_candidate_height_le_denote_l
    (h : M.Models KP) (C W r s : M.Domain) :
    js_candidate_height_le_schema.toBinarySchema.denote
      (js_candidate_height_le_env C W) r s ↔
      Js_candidate_height_le_d C W r s := by
  unfold js_candidate_height_le_schema
  exact readₛ js_candidate_height_le_sat_l h.1 ..

section CandidateHeightWellorder

variable (Z : M.Models ZF)

theoremₛ js_stack_candidate_height_wellorder_source_l
    {ω Psrc code relation Cfamily B ν indexGraph : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hCfamily : M.mem Cfamily Psrc) (hB : M.mem B Psrc)
    (hν : M.mem ν Psrc) (hindexGraph : M.mem indexGraph Psrc)
    (trB : M.TransitiveSet B) (candidateBound : M.MemberSubset Cfamily B)
    (index : Fn0_d Cfamily ν indexGraph)
    (indexTotal : ∀ r, M.mem r Cfamily →
      ∃ i, M.mem i ν ∧ Rd_entry_d r i indexGraph)
    (indexInjective : ∀ {r s i}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_entry_d r i indexGraph → Rd_entry_d s i indexGraph → r = s)
    (indexOrdinal : M.IsOrdinal ν)
    (rowTotal : ∀ r, M.mem r Cfamily →
      ∃ X η P A, Rd_quad_d r X η P A)
    (heightUnique : ∀ {r X η P A Y ζ Q E}, M.mem r Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d r Y ζ Q E → η = ζ)
    (wf : WellFounded M.mem)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily →
      Rd_quad_d r X η P A → M.IsOrdinal η)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A) :
    ∃ W Wle, M.mem W Psrc ∧ M.mem Wle Psrc ∧
      (∀ r s, Rd_entry_d r s W ↔ M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Js_candidate_height_strict_d Cfamily B ν indexGraph r s) ∧
      (∀ r s, Rd_entry_d r s Wle ↔ M.mem r Cfamily ∧ M.mem s Cfamily ∧
        (r = s ∨ Rd_entry_d r s W)) ∧
      (∀ r, M.mem r Cfamily → ¬ Rd_entry_d r r W) ∧
      (∀ r s t, M.mem r Cfamily → M.mem s Cfamily → M.mem t Cfamily →
        Rd_entry_d r s W → Rd_entry_d s t W → Rd_entry_d r t W) ∧
      (∀ r s, M.mem r Cfamily → M.mem s Cfamily →
        r = s ∨ Rd_entry_d r s W ∨ Rd_entry_d s r W) ∧
      WellFounded (fun r s => M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Rd_entry_d r s W ∧ r ≠ s) ∧
      (∀ r s t, M.mem r Cfamily → M.mem s Cfamily → M.mem t Cfamily →
        Rd_entry_d r s Wle → Rd_entry_d s t Wle → Rd_entry_d r t Wle) ∧
      (∀ r s, M.mem r Cfamily → M.mem s Cfamily →
        Rd_entry_d r s Wle ∨ Rd_entry_d s r Wle) ∧
      WellFounded (fun r s => M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Rd_entry_d r s Wle ∧ r ≠ s) ∧
      ∃ r, M.mem r Cfamily ∧ ∀ s, M.mem s Cfamily →
        r = s ∨ Rd_entry_d r s W := by
  let strictSchema := js_candidate_height_strict_schema
  let strictEnv : Env M 4 :=
    ⟨Fin.cases Cfamily (Fin.cases B (Fin.cases ν (fun _ => indexGraph))), fun _ => Cfamily⟩
  obtain_dep ⟨W, hW, _hWrel, hWraw⟩ :=
    sc_relation_source_l Z hω trPsrc smem theory strictSchema.toBinarySchema
      strictSchema.delta0 strictEnv
      (Fin.cases hCfamily (Fin.cases hB (Fin.cases hν (fun _ => hindexGraph))))
      hCfamily hCfamily
  have Wexact (r s : M.Domain) : Rd_entry_d r s W ↔
      M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Js_candidate_height_strict_d Cfamily B ν indexGraph r s := by
    exact (hWraw r s).trans (and_congr_right fun _ =>
      and_congr_right fun _ =>
        js_candidate_height_strict_denote_l (ZF.modelsKP Z) Cfamily B ν indexGraph r s)
  have strictData {r s : M.Domain} (h : Rd_entry_d r s W) :
      ∃ X η P A Y ζ Q E i j,
        Rd_quad_d r X η P A ∧ Rd_quad_d s Y ζ Q E ∧
        Rd_entry_d r i indexGraph ∧ Rd_entry_d s j indexGraph ∧
        (M.mem η ζ ∨ (η = ζ ∧ M.mem i j)) := by
    obtain_dep ⟨_hr, _hs, X, _hX, η, _hη, P, _hP, A, _hA, q, _hq,
      hpair, htriple, Y, _hY, ζ, _hζ, Q, _hQ, E, _hE, t, _ht,
      hpair', htriple', i, _hi, j, _hj, hri, hsj, hcomp⟩ :=
      (Wexact r s).mp h
    refine ⟨X, η, P, A, Y, ζ, Q, E, i, j,
      ⟨q, hpair, htriple⟩, ⟨t, hpair', htriple'⟩, hri, hsj, ?_⟩
    rcases hcomp with hmem | ⟨hext, hij⟩
    · exact Or.inl hmem
    · exact Or.inr ⟨(ZF.modelsKP Z).1.eq_of_same_members η ζ hext, hij⟩
  have strictIntro {r s X η P A Y ζ Q E i j : M.Domain}
      (hr : M.mem r Cfamily) (hs : M.mem s Cfamily)
      (rowR : Rd_quad_d r X η P A) (rowS : Rd_quad_d s Y ζ Q E)
      (hri : Rd_entry_d r i indexGraph) (hsj : Rd_entry_d s j indexGraph)
      (hcomp : M.mem η ζ ∨ (η = ζ ∧ M.mem i j)) :
      Rd_entry_d r s W := by
    have hrB : M.mem r B := candidateBound r hr
    have hsB : M.mem s B := candidateBound s hs
    obtain_dep ⟨hX, hη, hP, hA⟩ := Rd_quad_d.mem_l trB hrB rowR
    obtain_dep ⟨hY, hζ, hQ, hE⟩ := Rd_quad_d.mem_l trB hsB rowS
    obtain_dep ⟨q, hpair, tripleCode, htripleCode, hcode⟩ := rowR
    have h₀ := hcode.mem_l M trB hrB
    have h₁ := htripleCode.mem_l M trB h₀.2
    have hqB : M.mem q B := h₁.2
    obtain_dep ⟨t, hpair', tripleCode', htripleCode', hcode'⟩ := rowS
    have h₀' := hcode'.mem_l M trB hsB
    have h₁' := htripleCode'.mem_l M trB h₀'.2
    have htB : M.mem t B := h₁'.2
    refine (Wexact r s).mpr ⟨hr, hs,
      X, hX, η, hη, P, hP, A, hA, q, hqB, hpair,
      ⟨tripleCode, htripleCode, hcode⟩,
      Y, hY, ζ, hζ, Q, hQ, E, hE, t, htB, hpair',
      ⟨tripleCode', htripleCode', hcode'⟩,
      i, (index.bound_l hri).2, j, (index.bound_l hsj).2, hri, hsj, ?_⟩
    rcases hcomp with hmem | ⟨heq, hij⟩
    · exact Or.inl hmem
    · refine Or.inr ⟨?_, hij⟩
      intro x
      rw [heq]
  have strictIrrefl (r : M.Domain) (hr : M.mem r Cfamily) :
      ¬ Rd_entry_d r r W := by
    intro hrr
    obtain_dep ⟨X, η, P, A, Y, ζ, Q, E, i, j, rowR, rowS, hri, hsj, hcomp⟩ :=
      strictData hrr
    have hηζ : η = ζ := heightUnique hr rowR rowS
    have hij : i = j := (fn0_function_l (ZF.modelsKP Z) index).1.2 r i j hri hsj
    subst ζ
    subst j
    rcases hcomp with hmem | ⟨_, hmem⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) η hmem).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i hmem).elim
  have strictTrans {r s t : M.Domain}
      (hr : M.mem r Cfamily) (hs : M.mem s Cfamily) (ht : M.mem t Cfamily)
      (hrs : Rd_entry_d r s W) (hst : Rd_entry_d s t W) :
      Rd_entry_d r t W := by
    obtain_dep ⟨X, η, P, A, Y, ζ, Q, E, i, j, rowR, rowS, hri, hsj, hcomp₁⟩ :=
      strictData hrs
    obtain_dep ⟨Y', ζ', Q', E', Xt, θ, R, F, k, l, rowS', rowT, hsk, htl, hcomp₂⟩ :=
      strictData hst
    have hζζ : ζ = ζ' := heightUnique hs rowS rowS'
    have hjk : j = k := (fn0_function_l (ZF.modelsKP Z) index).1.2 s j k hsj hsk
    subst ζ'
    subst k
    have hcomp : M.mem η θ ∨ (η = θ ∧ M.mem i l) := by
      rcases hcomp₁ with hηζ | ⟨hηζ, hij⟩
      · rcases hcomp₂ with hζθ | ⟨hζθ, hjl⟩
        · exact Or.inl ((ordinal ht rowT).transitive ζ hζθ η hηζ)
        · exact Or.inl (by simpa [hζθ] using hηζ)
      · rcases hcomp₂ with hζθ | ⟨hζθ, hjl⟩
        · exact Or.inl (by simpa [hηζ] using hζθ)
        · have hil : M.mem i l :=
            (indexOrdinal.mem (index.bound_l htl).2).transitive j hjl i hij
          exact Or.inr ⟨hηζ.trans hζθ, hil⟩
    exact strictIntro hr ht rowR rowT hri htl hcomp
  have strictLinear (r s : M.Domain) (hr : M.mem r Cfamily) (hs : M.mem s Cfamily) :
      r = s ∨ Rd_entry_d r s W ∨ Rd_entry_d s r W := by
    by_cases hrs : r = s
    · exact Or.inl hrs
    · obtain_dep ⟨X, η, P, A, hrowR⟩ := rowTotal r hr
      obtain_dep ⟨Y, ζ, Q, E, hrowS⟩ := rowTotal s hs
      obtain_dep ⟨i, _hi, hri⟩ := indexTotal r hr
      obtain_dep ⟨j, _hj, hsj⟩ := indexTotal s hs
      rcases comparable hr hs hrowR hrowS with eq | ⟨_, hηζ, _, _⟩ | ⟨_, hζη, _, _⟩
      · have hηζ : η = ζ := Z.1.eq_of_same_members η ζ (fun x => by
          rw [eq.2.1])
        have hindex : M.mem i j ∨ i = j ∨ M.mem j i := by
          have h := KP.ordinal_trichotomy_l (ZF.modelsKP Z)
            (indexOrdinal.mem (index.bound_l hri).2)
            (indexOrdinal.mem (index.bound_l hsj).2)
          rcases h with hij | hij | hji
          · exact Or.inr (Or.inl hij)
          · exact Or.inl hij
          · exact Or.inr (Or.inr hji)
        rcases hindex with hij | hij | hji
        · exact Or.inr (Or.inl (strictIntro hr hs hrowR hrowS hri hsj (Or.inr ⟨hηζ, hij⟩)))
        · have hsi : Rd_entry_d s i indexGraph := by simpa [hij] using hsj
          exact (hrs (indexInjective hr hs hri hsi)).elim
        · exact Or.inr (Or.inr (strictIntro hs hr hrowS hrowR hsj hri (Or.inr ⟨hηζ.symm, hji⟩)))
      · exact Or.inr (Or.inl (strictIntro hr hs hrowR hrowS hri hsj (Or.inl hηζ)))
      · exact Or.inr (Or.inr (strictIntro hs hr hrowS hrowR hsj hri (Or.inl hζη)))
  let Rstrict : M.Domain → M.Domain → Prop := fun r s =>
    M.mem r Cfamily ∧ M.mem s Cfamily ∧ Rd_entry_d r s W ∧ r ≠ s
  have accAt : ∀ η i, M.IsOrdinal η → M.mem i ν →
      ∀ r, M.mem r Cfamily →
        (∃ X P A, Rd_quad_d r X η P A) →
        Rd_entry_d r i indexGraph → Acc Rstrict r := by
    intro η
    induction η using wf.induction with
    | h η ihHeight =>
      intro i
      induction i using wf.induction with
      | h i ihIndex =>
        intro _hη hi r hr hrow hri
        refine Acc.intro r ?_
        intro s hs
        rcases hs with ⟨hsC, _hrC, hsr, _hsrNe⟩
        obtain_dep ⟨Xs, ζ, Ps, As, Y, θ, Q, E, j, k, rowS, rowR, hsj, hrk, hcomp⟩ :=
          strictData hsr
        obtain_dep ⟨Xr, Pr, Ar, hrowR⟩ := hrow
        have hθη : θ = η := heightUnique hr rowR hrowR
        have hki : k = i := (fn0_function_l (ZF.modelsKP Z) index).1.2 r k i hrk hri
        subst θ
        subst k
        rcases hcomp with hζη | ⟨hζη, hji⟩
        · exact ihHeight ζ hζη j (ordinal hsC rowS) (index.bound_l hsj).2 s hsC
            ⟨Xs, Ps, As, rowS⟩ hsj
        · subst ζ
          exact ihIndex j hji _hη (index.bound_l hsj).2 s hsC ⟨Xs, Ps, As, rowS⟩ hsj
  have wfStrict : WellFounded Rstrict := by
    refine ⟨fun r => ?_⟩
    by_cases hr : M.mem r Cfamily
    · obtain_dep ⟨X, η, P, A, hrow⟩ := rowTotal r hr
      obtain_dep ⟨i, hi, hri⟩ := indexTotal r hr
      exact accAt η i (ordinal hr hrow) hi r hr ⟨X, P, A, hrow⟩ hri
    · refine Acc.intro r ?_
      intro s hs
      exact (hr hs.2.1).elim
  have least : ∃ r, M.mem r Cfamily ∧ ∀ s, M.mem s Cfamily →
      r = s ∨ Rd_entry_d r s W := by
    obtain_dep ⟨r₀, _X₀, _η₀, _P₀, _A₀, hr₀, _row₀⟩ := seed
    have search : ∀ r, M.mem r Cfamily →
        ∃ s, M.mem s Cfamily ∧ ∀ t, M.mem t Cfamily → s = t ∨ Rd_entry_d s t W := by
      intro r
      induction r using wfStrict.induction with
      | h r ih =>
        intro hr
        by_cases hmin : ∀ t, M.mem t Cfamily → t ≠ r → ¬ Rd_entry_d t r W
        · refine ⟨r, hr, ?_⟩
          intro t ht
          by_cases htr : t = r
          · exact Or.inl htr.symm
          · right
            rcases strictLinear r t hr ht with hrt | hrt | htrEdge
            · exact (htr hrt.symm).elim
            · exact hrt
            · exact (hmin t ht htr htrEdge).elim
        · have smaller : ∃ t, M.mem t Cfamily ∧ t ≠ r ∧ Rd_entry_d t r W := by
            apply Classical.byContradiction
            intro hNoSmaller
            exact hmin (fun t ht htNe htrEdge =>
              hNoSmaller ⟨t, ht, htNe, htrEdge⟩)
          obtain_dep ⟨t, ht, htNe, htrEdge⟩ := smaller
          exact ih t ⟨ht, hr, htrEdge, htNe⟩ ht
    exact search r₀ hr₀
  let leSchema := js_candidate_height_le_schema
  let leEnv : Env M 2 := js_candidate_height_le_env Cfamily W
  obtain_dep ⟨Wle, hWle, _hWlerel, hWleraw⟩ :=
    sc_relation_source_l Z hω trPsrc smem theory leSchema.toBinarySchema
      leSchema.delta0 leEnv (Fin.cases hCfamily (fun _ => hW)) hCfamily hCfamily
  have WleExact (r s : M.Domain) : Rd_entry_d r s Wle ↔
      M.mem r Cfamily ∧ M.mem s Cfamily ∧ (r = s ∨ Rd_entry_d r s W) := by
    refine (hWleraw r s).trans (and_congr_right fun _ =>
      and_congr_right fun _ => ?_)
    rw [js_candidate_height_le_denote_l (ZF.modelsKP Z) Cfamily W r s]
    change (M.SameMembers r s ∨ Rd_entry_d r s W) ↔
      (r = s ∨ Rd_entry_d r s W)
    constructor
    · rintro (hsame | hedge)
      · exact Or.inl ((ZF.modelsKP Z).1.eq_of_same_members r s hsame)
      · exact Or.inr hedge
    · rintro (rfl | hedge)
      · exact Or.inl (fun x => Iff.rfl)
      · exact Or.inr hedge
  have leTrans {r s t : M.Domain}
      (hr : M.mem r Cfamily) (hs : M.mem s Cfamily) (ht : M.mem t Cfamily)
      (hrs : Rd_entry_d r s Wle) (hst : Rd_entry_d s t Wle) :
      Rd_entry_d r t Wle := by
    have hrs' := (WleExact r s).mp hrs
    have hst' := (WleExact s t).mp hst
    rcases hrs'.2.2 with heq | hrsW
    · subst s
      exact hst
    · rcases hst'.2.2 with heq | hstW
      · subst t
        exact hrs
      · exact (WleExact r t).mpr ⟨hr, ht, Or.inr (strictTrans hr hs ht hrsW hstW)⟩
  have leLinear (r s : M.Domain) (hr : M.mem r Cfamily) (hs : M.mem s Cfamily) :
      Rd_entry_d r s Wle ∨ Rd_entry_d s r Wle := by
    rcases strictLinear r s hr hs with heq | hrs | hsr
    · subst s
      exact Or.inl ((WleExact r r).mpr ⟨hr, hr, Or.inl rfl⟩)
    · exact Or.inl ((WleExact r s).mpr ⟨hr, hs, Or.inr hrs⟩)
    · exact Or.inr ((WleExact s r).mpr ⟨hs, hr, Or.inr hsr⟩)
  let Rle : M.Domain → M.Domain → Prop := fun r s =>
    M.mem r Cfamily ∧ M.mem s Cfamily ∧ Rd_entry_d r s Wle ∧ r ≠ s
  have wfLe : WellFounded Rle := by
    refine ⟨fun r => ?_⟩
    have h := wfStrict.apply r
    induction h with
    | intro s hs ih =>
      refine Acc.intro s (fun r hr => ?_)
      apply ih r
      rcases hr with ⟨hrC, hsC, hrWle, hrNe⟩
      refine ⟨hrC, hsC, ?_, hrNe⟩
      have hspec := (WleExact r s).mp hrWle
      rcases hspec.2.2 with heq | hstrict
      · exact (hrNe heq).elim
      · exact hstrict
  exact ⟨W, Wle, hW, hWle, Wexact, WleExact, strictIrrefl,
    (fun r s t hr hs ht hrs hst => strictTrans hr hs ht hrs hst),
    strictLinear, wfStrict,
    (fun r s t hr hs ht hrs hst => leTrans hr hs ht hrs hst),
    leLinear, wfLe, least⟩

end CandidateHeightWellorder

section CertifiedCanonicalCofinalIndex

variable (Z : M.Models ZF)

theoremₛ js_stack_certified_canonical_cofinal_index_choice_l
    {ω Psrc code relation Cfamily B Ω ν τ indexGraph groundGraph stackHeight heightCarrier : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hCfamily : M.mem Cfamily Psrc) (hB : M.mem B Psrc)
    (trB : M.TransitiveSet B) (candidateBound : M.MemberSubset Cfamily B)
    (smallCfamily : ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Cfamily ξ)
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s Cfamily ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (actualHeight : Ra_height_d stackHeight heightCarrier)
    (actualMembers : ∀ x, M.mem x heightCarrier ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X)
    (ground : Fn0_d ν stackHeight groundGraph)
    (hground : M.mem groundGraph Psrc) (hν : M.mem ν Psrc)
    (groundCofinal : ∀ γ, M.mem γ stackHeight →
      ∃ i d, M.mem i ν ∧ Rd_entry_d i d groundGraph ∧ M.mem γ d)
    (smallGround : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ν μ)
    (index : Fn0_d Cfamily ν indexGraph)
    (hindexGraph : M.mem indexGraph Psrc)
    (indexTotal : ∀ r, M.mem r Cfamily →
      ∃ i, M.mem i ν ∧ Rd_entry_d r i indexGraph)
    (indexInjective : ∀ {r s i}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_entry_d r i indexGraph → Rd_entry_d s i indexGraph → r = s)
    (indexOrdinal : M.IsOrdinal ν)
    (rowTotal : ∀ r, M.mem r Cfamily →
      ∃ X η P A, Rd_quad_d r X η P A)
    (heightUnique : ∀ {r X η P A Y ζ Q E}, M.mem r Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d r Y ζ Q E → η = ζ)
    (wf : WellFounded M.mem)
    (forbidden : ∀ {r X η P A}, M.mem r Cfamily →
      Rd_quad_d r X η P A → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) :
    ∃ W Wle, M.mem W Psrc ∧ M.mem Wle Psrc ∧
      (∀ r s, Rd_entry_d r s W ↔ M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Js_candidate_height_strict_d Cfamily B ν indexGraph r s) ∧
      (∀ r s, Rd_entry_d r s Wle ↔ M.mem r Cfamily ∧ M.mem s Cfamily ∧
        (r = s ∨ Rd_entry_d r s W)) ∧
      (∀ r, M.mem r Cfamily → ¬ Rd_entry_d r r W) ∧
      (∀ r s t, M.mem r Cfamily → M.mem s Cfamily → M.mem t Cfamily →
        Rd_entry_d r s W → Rd_entry_d s t W → Rd_entry_d r t W) ∧
      (∀ r s, M.mem r Cfamily → M.mem s Cfamily →
        r = s ∨ Rd_entry_d r s W ∨ Rd_entry_d s r W) ∧
      WellFounded (fun r s => M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Rd_entry_d r s W ∧ r ≠ s) ∧
      (∀ r s t, M.mem r Cfamily → M.mem s Cfamily → M.mem t Cfamily →
        Rd_entry_d r s Wle → Rd_entry_d s t Wle → Rd_entry_d r t Wle) ∧
      (∀ r s, M.mem r Cfamily → M.mem s Cfamily →
        Rd_entry_d r s Wle ∨ Rd_entry_d s r Wle) ∧
      WellFounded (fun r s => M.mem r Cfamily ∧ M.mem s Cfamily ∧
        Rd_entry_d r s Wle ∧ r ≠ s) ∧
      (∃ r, M.mem r Cfamily ∧ ∀ s, M.mem s Cfamily →
        r = s ∨ Rd_entry_d r s W) ∧
      ∃ D G F R, M.mem D Psrc ∧ M.mem G Psrc ∧
      Fn0_d D Cfamily G ∧
      (∀ d r, Rd_entry_d d r G → Js_certified_cofinal_least_d D Cfamily B Wle d r) ∧
      M.mem F Psrc ∧ M.mem R Psrc ∧ Fn0_d D Cfamily F ∧
      (∀ r, M.mem r R ↔ ∃ d, M.mem d D ∧ Rd_entry_d d r F) ∧
      M.MemberSubset R Cfamily ∧
      (∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ) ∧
      (∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ξ) ∧
      (∀ {r X η P A}, M.mem r R → Rd_quad_d r X η P A →
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) ∧
      ∀ γ, M.mem γ stackHeight → ∃ r X η P A,
        M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem γ η ∧
          ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η := by
  obtain_dep ⟨W, Wle, hW, hWle, Wexact, WleExact, strictIrrefl,
    strictTrans, strictLinear, wfStrict, leTrans, leLinear, wfLe, least⟩ :=
    js_stack_candidate_height_wellorder_source_l Z hω trPsrc smem theory
      hCfamily hB hν hindexGraph trB candidateBound index indexTotal
      indexInjective indexOrdinal rowTotal heightUnique wf ordinal comparable seed
  refine ⟨W, Wle, hW, hWle, Wexact, WleExact, strictIrrefl,
    (fun r s t hr hs ht hrs hst =>
      strictTrans (r := r) (s := s) (t := t) hr hs ht hrs hst),
    strictLinear, wfStrict,
    (fun r s t hr hs ht hrs hst =>
      leTrans (r := r) (s := s) (t := t) hr hs ht hrs hst),
    leLinear, wfLe, least, ?_⟩
  exact js_stack_certified_cofinal_index_choice_l (W := Wle) Z hω trPsrc smem theory
    hCfamily hB trB candidateBound smallCfamily seed ordinal layers higher comparable
    actualHeight actualMembers ground hground hν groundCofinal smallGround
    hWle (fun r s t hr hs ht hrs hst =>
      leTrans (r := r) (s := s) (t := t) hr hs ht hrs hst)
    leLinear wfLe forbidden

end CertifiedCanonicalCofinalIndex

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

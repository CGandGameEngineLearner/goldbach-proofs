import Conjectures.YesMetaSetTheory.JensenSteelCriticalTraceFamily.CoverComparisonOriginalLeg
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.CoveringTerminalWeaselFactor

/-! # 拥有者内的短限制图源构造

在实际首步扩张子的拥有者中恢复原短因子所用的坐标集、有限支撑空间及限制图。
限制图的逐行识别为终端弱覆盖论证的序数编码提供源内输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在实际拥有者 `O` 内分离短因子选出的同一支撑空间和同一限制图。 -/
theoremₛ js_cover_owner_short_graph_source_l
    {ω κ K O R L F B H G : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hB : M.mem B O)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (restricted : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H) :
    ∃ H₀ C G₀,
      M.mem H₀ O ∧ M.mem C O ∧ M.mem G₀ O ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H₀ ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C F ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G₀ F H₀ ∧ H₀ = H ∧ G₀ = G := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, _, _, hF, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  obtain_dep ⟨H₀, hH₀O, hH₀⟩ := (owner.sequences_l (ZF.modelsKP Z)).1 B hB
  obtain_dep ⟨C, hCO, hRange⟩ :=
    sc_range_source_l Z owner.omega owner.transitive model owner.theory hF
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have read x y : φ.denote ρ x y ↔ Rd_entry_d x y F :=
    readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨G₀, hG₀O, hG₀rel, hG₀spec⟩ :=
    sc_relation_source_l Z owner.omega owner.transitive model owner.theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      ρ (fun _ => hF) hH₀O hCO
  have rows x y : Rd_entry_d x y G₀ ↔
      M.mem x H₀ ∧ M.mem y C ∧ Rd_entry_d x y F :=
    (hG₀spec x y).trans (and_congr_right fun _ => and_congr_right fun _ => read x y)
  have hG₀restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G₀ F H₀ := by
    refine ⟨hG₀rel, fun x y => ?_⟩
    constructor
    · intro hxy
      obtain_dep ⟨hx, _, hxyF⟩ := (rows x y).mp hxy
      exact ⟨hx, hxyF⟩
    · rintro ⟨hx, hxyF⟩
      have hy : M.mem y C := (hRange y).mpr ⟨x, hxyF⟩
      exact (rows x y).mpr ⟨hx, hy, hxyF⟩
  have hH₀H : H₀ = H := Z.1.eq_of_same_members H₀ H fun f =>
    (hH₀ f).trans (space f).symm
  have hG₀G : G₀ = G := by
    rw [hH₀H] at hG₀restrict
    exact Structure.IsRestrictionOf.eq Z.1 hG₀restrict restricted
  exact ⟨H₀, C, G₀, hH₀O, hCO, hG₀O, hH₀, hRange, hG₀restrict, hH₀H, hG₀G⟩

/-- 覆盖基数小于原扩张子的长度时，在拥有者内分离有界截段与参数坐标的并。
    其余情形直接取原扩张子的全部坐标。 -/
theoremₛ js_cover_owner_short_factor_mem_l
    {ω κ K O R L F μ n a θ B H G : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ j, Rd_entry_d j x a))
    (full : ¬ M.mem μ L → B = L ∧ G = F)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restricted : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H) :
    M.mem B O ∧ M.mem H O ∧ M.mem G O := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, _, hLO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  have hBO : M.mem B O := by
    by_cases μL : M.mem μ L
    · have hμO := owner.transitive L hLO μ μL
      have haO := (owner.read_source_l Z).functions n L a hn (owner.transitive L hLO) support
      obtain_dep ⟨A, hAO, range⟩ := sc_range_source_l Z owner.omega owner.transitive model owner.theory haO
      let φ : UnarySchema 2 := {
        code := closedₛ .disj (.disj (.mem .newest (.bound 1))
          (Formula.extensionalEq .newest (.bound 1))) (.mem .newest (.bound 2)) }
      let ρ : Env M 2 := ⟨Fin.cases μ (fun _ => A), fun _ => μ⟩
      have read x : φ.denote ρ x ↔ (M.mem x μ ∨ x = μ) ∨ M.mem x A := by
        simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_extensionalEq_iff_eq Z.1]
        rfl
      have atSucc x : M.mem x θ ↔ M.mem x μ ∨ x = μ := by
        apply (succ x).trans
        exact ⟨fun h => h.imp id (Z.1.eq_of_same_members x μ), fun h => h.imp id (by
          intro eq t
          subst x
          rfl)⟩
      obtain_dep ⟨B₀, hB₀O, rows⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive
        model owner.theory φ (by
          simp only [schema_read, φ]
          exact .disj (.disj (.mem ..) (.atom ..)) (.mem ..))
        ρ (Fin.cases hμO (fun _ => hAO)) hLO
      have same := Z.1.eq_of_same_members B₀ B fun x =>
        (rows x).trans ((and_congr_right fun _ =>
          (read x).trans (or_congr (atSucc x).symm (range x))).trans (cut x).symm)
      exact same ▸ hB₀O
    · exact (full μL).1.symm ▸ hLO
  obtain_dep ⟨H₀, _, G₀, hH₀O, _, hG₀O, _, _, _, sameH, sameG⟩ :=
    js_cover_owner_short_graph_source_l Z owner locality hBO space restricted
  exact ⟨hBO, sameH ▸ hH₀O, sameG ▸ hG₀O⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

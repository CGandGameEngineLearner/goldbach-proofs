import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortSeedFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 长支撑分支的拥有者内单坐标序数行

在原根中只构造一次定义于单坐标空间的零坐标投影。对每个覆盖段序数，
原拥有者在实际代表池中取由该投影与该序数的单坐标支撑组成的行。
短因子将此行送到原种子，故它在指定短坍塌中的值是该序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 长支撑分支在原拥有者内构造实际查询所需的整张序数图。
    支撑索引集和代表乘积也由原拥有者的闭包获得。 -/
theoremₛ js_cover_short_singleton_rows_l
    {ω ν K X R μ κO KO O RO L F c d j B F₀ H θ parameterSupport powerν G A
      J O₀ U₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ N e₀ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κO KO O RO)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O RO ν L F)
    (original : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν L F c d j)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (hν : M.TransitiveSet ν) (hL : M.TransitiveSet L) (hμ : M.TransitiveSet μ) (hμL : M.mem μ L)
    (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x parameterSupport))
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (shortFamily : Em_source_d ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J O₀ U₀ A₀ p₀ T₀ V₀)
    (limit : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (tr : M.TransitiveSet N) (collapse : Wc_graph_d C₀ W₀ e₀)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ N)
    (power : Source_d X ν powerν)
    (boundedPool : ∀ n D f, M.mem n ω → Ep_space_d ν n D → M.mem f X →
      Fn0_d D powerν f → M.mem f G)
    (hBO : M.mem B O) (hGO : M.mem G O) (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) A J G) :
    M.mem μ O ∧ M.mem J O ∧ M.mem A O ∧
    ∃ ordinalRows, M.mem ordinalRows O ∧ Fn0_d μ A ordinalRows ∧
      ∀ x w, Rd_entry_d x w ordinalRows →
        ∃ a f, KPair_d M w a f ∧ Ep_value_d q₀ e₀ a f x := by
  have below : M.MemberSubset B L := fun x hx => ((cut x).mp hx).1
  have retained : M.MemberSubset μ B := fun x hx =>
    (cut x).mpr ⟨hL μ hμL x hx, Or.inl ((succ x).mpr (Or.inl hx))⟩
  obtain_dep ⟨X', R', Y, S, J', O', U', A', p', T', V', q, b, C, W, i, e,
    mx, _, full, originalLimit, model, originalCollapse, originalBij, _, _, _, _, _⟩ := original
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 rootModel.1
  subst X' R'
  have fixed := (js_cover_short_seed_collapse_l Z root family coherent atoms normal hν hL hμ
    below retained supports restriction full originalLimit model originalCollapse originalBij
    shortFamily system limit tr collapse bij).2
  obtain_dep ⟨one, ⟨zero, hz, hs⟩, h1ω⟩ := root.omega.exists_ordinalOne_mem
  have h0one : M.mem zero one := hs.predecessor_mem
  have singleton i (hi : M.mem i one) : i = zero :=
    ((hs i).mp hi).elim (fun h => (hz i h).elim) (Z.1.eq_of_same_members i zero)
  obtain_dep ⟨D, _, space⟩ := root.space_l Z h1ω
  obtain_dep ⟨f, hfX, coord⟩ := root.coordinate_l Z h1ω space h0one
  have hfPower : Fn0_d D powerν f := coord.1.retarget_l fun _ y hfy => by
    have hy := (coord.1.bound_l hfy).2
    exact (power y).mpr ⟨root.transitive ν root.cardinal_mem y hy, hν y hy⟩
  have hfG : M.mem f G := boundedPool one D f h1ω space hfX hfPower
  have hfO : M.mem f O := owner.transitive G hGO f hfG
  obtain_dep ⟨_, _, hLO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  have hμO : M.mem μ O := owner.transitive L hLO μ hμL
  have h1O : M.mem one O := owner.transitive ω owner.omega_mem one h1ω
  have h0O : M.mem zero O := owner.transitive one h1O zero h0one
  have hJO : M.mem J O := ep_indices_mem_l Z owner hBO system.indices
  obtain_dep ⟨P, hPO, productP⟩ := (owner.algebra_l (ZF.modelsKP Z)).product J G hJO hGO
  have same : P = A := Z.1.eq_of_same_members P A fun w => (productP w).trans (product w).symm
  have hAO : M.mem A O := same ▸ hPO
  obtain_dep ⟨_, ownerModel⟩ := owner.code
  let ρ : Env M 5 := ⟨Fin.cases J (Fin.cases zero (Fin.cases one (Fin.cases f (fun _ => B)))),
    fun _ => B⟩
  let φ : BinarySchema 5 := { code := closedₛ (Formula.existsMem (.bound 2)
    (.conj (kpair0_m (.bound 1) .newest (.bound 6))
      (.conj (fn0_m (.bound 5) (.bound 7) .newest)
        (rd_entry0_m (.bound 4) (.bound 2) .newest)))) }
  have sat x w : φ.denote ρ x w ↔ ∃ a, M.mem a J ∧ KPair_d M w a f ∧
      Fn0_d one B a ∧ Rd_entry_d zero x a := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1, fn0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  have total x (hx : M.mem x μ) : ∃ w, M.mem w A ∧ φ.denote ρ x w := by
    have hxB := retained x hx
    obtainₛ a, ha, spec := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hxB
    have fn := fn0_of_function_l (ZF.modelsKP Z) ha
    have inj i j y (hi : Rd_entry_d i y a) (hj : Rd_entry_d j y a) : i = j :=
      (singleton i (fn.bound_l hi).1).trans (singleton j (fn.bound_l hj).1).symm
    have haJ := (system.indices a).mpr ⟨one, h1ω, fn, inj⟩
    have entry := (spec zero x).mpr ⟨h0one, rfl⟩
    obtain_dep ⟨w, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
    exact ⟨w, (product w).mpr ⟨a, haJ, f, hfG, pair⟩, (sat x w).mpr ⟨a, haJ, pair, fn, entry⟩⟩
  obtain_dep ⟨rows, hrows, fn, selected⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive ownerModel owner.theory φ
      (by
        simp only [schema_read, φ]
        exact .existsMem _ (.conj (kpair0_delta_l ..)
          (.conj (fn0_delta_l ..) (rd_entry0_delta_l ..))))
      ρ (Fin.cases hJO (Fin.cases h0O (Fin.cases h1O (Fin.cases hfO (fun _ => hBO)))))
      hμO hAO total
  refine ⟨hμO, hJO, hAO, rows, hrows, fn, ?_⟩
  intro x w entry
  obtain_dep ⟨a, haJ, pair, ha, zeroValue⟩ := (sat x w).mp (selected x w entry)
  obtain_dep ⟨E, _, repr⟩ := ep_repr_exists_l Z shortFamily system limit haJ ha space hfX
    (coord.1.mono_target_l (root.transitive ν root.cardinal_mem))
  have seed : Ep_seed_d ν B q₀ x E := ⟨one, a, zero, D, f, ha, zeroValue, space, coord, repr⟩
  exact ⟨a, f, pair, E, repr, fixed x E (fn.bound_l entry).1 seed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

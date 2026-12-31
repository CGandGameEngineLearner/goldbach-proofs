import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_BranchPrefixClosure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_MaximalBranch
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_SuccessorPaths

/-! # 沿实际迭代分支的路径全域性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


include Z in
/-- 一步边保留原树序。后继使用实际的树前驱，极限使用共尾的入腿。
    若这些边在所选分支上全域，则每对可比节点之间都有实际合成路径。 -/
theorem it_branch_path_closure_l {α T B A p E : M.Domain}
    (tree : It_order_d α T) (branch : It_maximal_branch_d α T B)
    (index : Fn0_d A B p)
    (edgeOrder : ∀ a b, Rd_entry_d a b E →
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ Rd_entry_d i j T)
    (successor : ∀ a i j, Rd_entry_d a i p → M.mem j B → It_pred_d T i j →
      ∃ b, Rd_entry_d b j p ∧ Rd_entry_d a b E)
    (limitLegs : ∀ j, M.mem j B → M.IsLimitOrdinal j → ∀ i, M.mem i j →
      ∃ k, M.mem k j ∧ Rd_entry_d k j T ∧ (i = k ∨ M.mem i k) ∧
        ∀ a, Rd_entry_d a k p → ∃ b, Rd_entry_d b j p ∧ Rd_entry_d a b E) :
    ∃ H, Di_step_closure_d A E H ∧
      (∀ a b i j, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a b H →
        Rd_entry_d i j T) ∧
      ∀ a i j, Rd_entry_d a i p → M.mem j B → Rd_entry_d i j T →
        ∃ b, Rd_entry_d b j p ∧ Rd_entry_d a b H := by
  obtain ⟨H, paths⟩ := di_step_closure_l Z A E
  have fn := fn0_function_l (ZF.modelsKP Z) index
  refine ⟨H, paths, ?_, ?_⟩
  · intro a b i j ai bj ab
    obtainₛ V, read := ⟪v ∈ A | ∃ k ∈ B, Rd_entry_d(v, k, p) ∧ Rd_entry_d(i, k, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
    have closed (v : M.Domain) (hv : M.mem v V) (w : M.Domain) (hw : M.mem w A)
        (vw : Rd_entry_d v w E) : M.mem w V := by
      obtain ⟨_, k, _, vk, ik⟩ := (read v).mp hv
      obtain ⟨l, m, vl, wm, lm⟩ := edgeOrder v w vw
      have same := fn.1.2 v l k vl vk
      subst l
      exact (read w).mpr ⟨hw, m, (index.bound_l wm).2, wm, tree.trans i k m ik lm⟩
    have iB := (index.bound_l ai).2
    have aV := (read a).mpr ⟨(index.bound_l ai).1, i, iB, ai, tree.refl i (branch.subset i iB)⟩
    have bV := paths.invariant a b V ab (fun v hv => ((read v).mp hv).1) closed aV
    obtain ⟨_, k, _, bk, ik⟩ := (read b).mp bV
    exact fn.1.2 b k j bk bj ▸ ik
  · intro a i j ai jB ij
    apply Classical.byContradiction
    intro absent
    obtainₛ W, read := ⟪v ∈ B | Rd_entry_d(i, v, T) ∧
      ¬ ∃ b ∈ A, Rd_entry_d(b, v, p) ∧ Rd_entry_d(a, b, H)⟫ using (kp_pair_l (ZF.modelsKP Z))
    have jW := (read j).mpr ⟨jB, ij, fun ⟨b, _, bj, ab⟩ => absent ⟨b, bj, ab⟩⟩
    obtain ⟨v, vW, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨j, jW⟩
    obtain ⟨vB, iv, noPath⟩ := (read v).mp vW
    have vα := branch.subset v vB
    have aA := (index.bound_l ai).1
    have append (k : M.Domain) (kv : M.mem k v) (kB : M.mem k B)
        (ik : Rd_entry_d i k T)
        (last : ∀ b, Rd_entry_d b k p → ∃ c, Rd_entry_d c v p ∧ Rd_entry_d b c E) : False := by
      have earlier : ∃ b, M.mem b A ∧ Rd_entry_d b k p ∧ Rd_entry_d a b H := by
        apply Classical.byContradiction
        intro missing
        exact least k ((read k).mpr ⟨kB, ik, missing⟩) kv
      obtain ⟨b, bA, bk, ab⟩ := earlier
      obtain ⟨c, cv, bc⟩ := last b bk
      have cA := (index.bound_l cv).1
      exact noPath ⟨c, cA, cv, paths.comp a b c ab (paths.step b c bA cA bc)⟩
    rcases tree.forward i v iv with same | lt
    · exact noPath ⟨a, aA, same ▸ ai, paths.identity a aA⟩
    rcases (tree.ordinal.mem vα).classify Z.1 with empty | ⟨w, _, succ⟩ | lim
    · exact empty i lt
    · obtain ⟨k, pred⟩ := tree.predecessor w v vα succ
      have kα := tree.ordinal.transitive v vα k pred.1
      have kv := (pred.2 k).mpr (Or.inr (tree.refl k kα))
      have ik := ((pred.2 i).mp iv).resolve_left (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) v (eq ▸ lt))
      exact append k pred.1 (branch.down k v kv vB) ik (fun b bk => successor b k v bk vB pred)
    · obtain ⟨k, smaller, kv, atLeast, leg⟩ := limitLegs v vB lim i lt
      have ik : Rd_entry_d i k T := by
        rcases tree.chain i k v iv kv with ik | ki
        · exact ik
        rcases atLeast with rfl | smaller
        · exact ki
        exact (tree.not_reverse_l (ZF.modelsKP Z) smaller ki).elim
      exact append k smaller (branch.down k v kv vB) ik leg

end YesMetaZFC.SetTheory.LargeCardinal

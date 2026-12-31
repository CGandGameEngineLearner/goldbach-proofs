import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseRealCode
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- One positive bit at the address of two enumerated stages. -/
def Lcrt_stage_bit_d (ω E Code C : M.Domain)
    (tag : Fin 5 → M.Domain) (i j x y : M.Domain) : Prop :=
  Rd_entry_d i x E ∧ Rd_entry_d j y E ∧
    ∃ key, M.mem key ω ∧ Lcrt_address_d Code (tag 1) i j key ∧ M.mem key C

theoremₛ Lcrt_stage_bit_d.tree_l
    {ω U α T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U α T Q G E W Code C tag)
    {i j x y : M.Domain} (test : Lcrt_stage_bit_d ω E Code C tag i j x y) :
    Rd_entry_d x y T := by
  obtain_dep ⟨hx, hy, key, _, address, bit⟩ := test
  exact (real.tree_read address hx hy).mp bit

/-- A finite schedule tests its earlier selected stages for compatibility.
    At position `a`, if the enumeration at `a` hits a tree stage, use that
    stage as the deadline. The schedule domain is a finite part of omega
    while the tree length can be any ordinal enumerated by the real code. -/
def Lcrt_finite_stage_tests_d (n ω α E Code C Idx : M.Domain)
    (tag : Fin 5 → M.Domain) : Prop :=
  (∀ a b i j x y, M.mem a n → M.mem b n → M.mem a b →
    Rd_entry_d a i Idx → Rd_entry_d b j Idx →
    Rd_entry_d i x E → Rd_entry_d j y E →
    Lcrt_stage_bit_d ω E Code C tag i j x y) ∧
  (∀ a j d x, M.mem a n → M.mem d α →
    Rd_entry_d a d E → Rd_entry_d a j Idx → Rd_entry_d j x E →
    Lcrt_stage_bit_d ω E Code C tag a j d x)

theoremₛ lcrt_finite_stage_tests_restrict_l
    {n m ω α E Code C Idx : M.Domain} {tag : Fin 5 → M.Domain}
    (subset : M.MemberSubset m n)
    (tests : Lcrt_finite_stage_tests_d n ω α E Code C Idx tag) :
    Lcrt_finite_stage_tests_d m ω α E Code C Idx tag := by
  refine ⟨?_, ?_⟩
  · intro a b i j x y ha hb
    exact tests.1 a b i j x y (subset a ha) (subset b hb)
  · intro a j d x ha
    exact tests.2 a j d x (subset a ha)

/-- The graph of stages selected by the schedule generates this predecessor
    closure in the actual iteration tree. -/
set_predicate Lcrt_stage_predecessor_d / lcrt_stage_predecessor_m
    (ω Idx E T p) in M :=
  ⟪∃ a ∈ ω, ∃ i x, rd_entry0_sat_l(a, i, Idx) ∧
    rd_entry0_sat_l(i, x, E) ∧ rd_entry0_sat_l(p, x, T)⟫

/-- Passing the tests on every finite initialSegment yields an actual cofinal
    branch. For each target stage, its own enumeration index supplies the
    deadline, so no cofinality assumption on a given sequence is needed. -/
theoremₛ lcrt_predecessor_branch_of_finite_tests_l
    {ω α U T Q G E W Code C Idx : M.Domain} {tag : Fin 5 → M.Domain}
    (omegaLimit : M.IsLimitOrdinal ω)
    (real : Lcrt_tree_real_d Z ω U α T Q G E W Code C tag)
    (order : It_order_d α T)
    (stages : M.MemberSubset α U)
    (stageIndex : Fn0_d ω ω Idx)
    (selectedStage : ∀ a i x, Rd_entry_d a i Idx → Rd_entry_d i x E → M.mem x α)
    (tests : ∀ n, M.mem n ω → Lcrt_finite_stage_tests_d n ω α E Code C Idx tag) :
    ∃ B, It_branch_d α T B ∧
      ∀ p, M.mem p B ↔ Lcrt_stage_predecessor_d ω Idx E T p := by
  obtainₛ B, bs := ⟪p ∈ α | Lcrt_stage_predecessor_d(ω, Idx, E, T, p)⟫ via Z
  have predecessor p : M.mem p B ↔ Lcrt_stage_predecessor_d ω Idx E T p := by
    refine (bs p).trans ⟨And.right, ?_⟩
    intro h
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ := h
    exact ⟨(order.bound p x hpx).1, a, ha, i, x, hai, hix, hpx⟩
  have compatible {a b i j x y : M.Domain} (hb : M.mem b ω)
      (hab : M.mem a b) (hai : Rd_entry_d a i Idx) (hbj : Rd_entry_d b j Idx)
      (hix : Rd_entry_d i x E) (hjy : Rd_entry_d j y E) :
      Rd_entry_d x y T := by
    obtain_dep ⟨n, hn, hbn⟩ := omegaLimit.2.2 b hb
    have han := (omegaLimit.1.mem hn).transitive b hbn a hab
    exact Lcrt_stage_bit_d.tree_l Z real ((tests n hn).1 a b i j x y han hbn hab hai hbj hix hjy)
  refine ⟨B, ⟨?_, ?_, ?_, ?_⟩, predecessor⟩
  · intro p hp
    exact ((bs p).mp hp).1
  · intro p q hp hq
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ := (predecessor p).mp hp
    obtain_dep ⟨b, hb, j, y, hbj, hjy, hqy⟩ := (predecessor q).mp hq
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
        (omegaLimit.1.mem ha) (omegaLimit.1.mem hb) with rfl | hab | hba
    · have ij := (fn0_function_l (ZF.modelsKP Z) stageIndex).1.2 a i j hai hbj
      subst j
      have xy := (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 i x y hix hjy
      subst y
      exact order.chain p q x hpx hqy
    · exact order.chain p q y (order.trans p x y hpx (compatible hb hab hai hbj hix hjy)) hqy
    · exact order.chain p q x hpx (order.trans q y x hqy (compatible ha hba hbj hai hjy hix))
  · intro p q hpq hq
    obtain_dep ⟨a, ha, i, x, hai, hix, hqx⟩ := (predecessor q).mp hq
    exact (predecessor p).mpr ⟨a, ha, i, x, hai, hix, order.trans p q x hpq hqx⟩
  · intro p hp
    obtain_dep ⟨a, had⟩ := real.onto p (stages p hp)
    have ha := (real.enumeration.bound_l had).1
    obtain_dep ⟨j, hj, haj⟩ := stageIndex.2.1 a ha
    obtain_dep ⟨x, _, hjx⟩ := real.enumeration.2.1 j hj
    obtain_dep ⟨n, hn, han⟩ := omegaLimit.2.2 a ha
    have hpx := Lcrt_stage_bit_d.tree_l Z real ((tests n hn).2 a j p x han hp had haj hjx)
    refine ⟨x, (predecessor x).mpr ⟨a, ha, j, x, haj, hjx, ?_⟩,
      order.forward p x hpx⟩
    exact order.refl x (selectedStage a j x haj hjx)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

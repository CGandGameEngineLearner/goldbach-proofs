import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCofinalStageTest


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Lcrt_least_index_spec_d / lcrt_least_index_spec_m
    (ω E x i) in M :=
  ⟪rd_entry0_sat_l(i, x, E) ∧
    ∀ j ∈ ω, rd_entry0_sat_l(j, x, E) → esp_eq(i, j) ∨ i ∈ j⟫

/-- The least internal-omega representative of each enumerated point. -/
structure Lcrt_least_index_d (Z : M.Models ZF) (ω U E Sel : M.Domain) : Prop where
  function : Fn0_d U ω Sel
  value : ∀ x i, Rd_entry_d x i Sel → Rd_entry_d i x E
  least : ∀ x i, Rd_entry_d x i Sel → ∀ j, M.mem j ω → Rd_entry_d j x E →
    i = j ∨ M.mem i j

/-- Every point of the enumerated carrier has a least internal-omega index. -/
theoremₛ lcrt_least_index_exists_l {ω U E : M.Domain}
    (hw : M.IsOmega ω) (e : Fn0_d ω U E)
    (onto : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E) :
    ∃ Sel, Lcrt_least_index_d Z ω U E Sel := by
  obtainₛ Sel, raw, read := ⟪x ∈ U ↦ i ∈ ω |
    Lcrt_least_index_spec_d(ω, E, x, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨i, hi⟩ := onto x hx
    have hiω : M.mem i ω := (e.bound_l hi).1
    obtainₛ A, readA := ⟪j ∈ ω | rd_entry0_sat_l(j, x, E)⟫ via₀ (ZF.modelsKP Z)
    have subA : M.MemberSubset A ω := fun j hj => ((readA j).mp hj).1
    obtain_dep ⟨lo, hlo, hleast⟩ :=
      (hw.isOrdinal (ZF.modelsKP Z)).least_eq_l Z.1
        subA ⟨i, (readA i).mpr ⟨hiω, hi⟩⟩
    obtain_dep ⟨hloω, hlox⟩ := (readA lo).mp hlo
    have hleast' : ∀ j, M.mem j ω → Rd_entry_d j x E → lo = j ∨ M.mem lo j :=
      fun j hj hxj => hleast j ((readA j).mpr ⟨hj, hxj⟩)
    exact ⟨lo, hlox, hleast'⟩
  case unique =>
    intro x hx i j hi hj
    have ord := hw.isOrdinal (ZF.modelsKP Z)
    have hiω : M.mem i ω := (e.bound_l hi.1).1
    have hjω : M.mem j ω := (e.bound_l hj.1).1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
        (ord.mem hiω) (ord.mem hjω) with eq | hij | hji
    · exact eq
    · rcases hj.2 i hiω hi.1 with eq | hji'
      · exact eq.symm
      · have hii := (hw.members_areOrdinals (ZF.modelsKP Z) i hiω).transitive
          j hji' i hij
        exact (ord.wellOrder.linear.irrefl i hiω hii).elim
    · rcases hi.2 j hjω hj.1 with eq | hij'
      · exact eq
      · have hjj := (hw.members_areOrdinals (ZF.modelsKP Z) j hjω).transitive
          i hij' j hji
        exact (ord.wellOrder.linear.irrefl j hjω hjj).elim
  case bound =>
    intro x i hx hi
    exact (e.bound_l hi.1).1
  refine ⟨Sel, fn0_of_function_l (ZF.modelsKP Z) raw, ?_, ?_⟩
  · intro x i hxi
    exact ((read x i).mp hxi).2.1
  · intro x i hxi j hj hxj
    exact ((read x i).mp hxi).2.2 j hj hxj

theoremₛ Lcrt_least_index_d.index_l {ω U E Sel : M.Domain}
    (sel : Lcrt_least_index_d Z ω U E Sel) {x : M.Domain} (hx : M.mem x U) :
    ∃ i, Rd_entry_d x i Sel ∧ Rd_entry_d i x E := by
  obtain_dep ⟨i, _, hxi⟩ := sel.function.2.1 x hx
  exact ⟨i, hxi, sel.value x i hxi⟩

/-- Least representatives give a relational embedding of the carrier in omega. -/
theoremₛ Lcrt_least_index_d.index_embedding_l {ω U E Sel : M.Domain}
    (e : Fn0_d ω U E) (sel : Lcrt_least_index_d Z ω U E Sel) :
    ∀ x y i j, Rd_entry_d x i Sel → Rd_entry_d y j Sel → i = j → x = y := by
  intro x y i j hxi hyj hij
  have hix := sel.value x i hxi
  have hjy := sel.value y j hyj
  subst j
  exact (fn0_function_l (ZF.modelsKP Z) e).1.2 i x y hix hjy

/-- Equality bits depend only on the two enumerated points. -/
theoremₛ Lcrt_tree_real_d.equality_bit_invariant_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j i' j' k k' x y : M.Domain}
    (address : Lcrt_address_d Code (tag 0) i j k)
    (address' : Lcrt_address_d Code (tag 0) i' j' k')
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E)
    (ex' : Rd_entry_d i' x E) (ey' : Rd_entry_d j' y E) :
    M.mem k C ↔ M.mem k' C :=
  (real.equality_read address ex ey).trans
    (real.equality_read address' ex' ey').symm

/-- Tree bits depend only on the two enumerated points. -/
theoremₛ Lcrt_tree_real_d.tree_bit_invariant_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j i' j' k k' x y : M.Domain}
    (address : Lcrt_address_d Code (tag 1) i j k)
    (address' : Lcrt_address_d Code (tag 1) i' j' k')
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E)
    (ex' : Rd_entry_d i' x E) (ey' : Rd_entry_d j' y E) :
    M.mem k C ↔ M.mem k' C :=
  (real.tree_read address ex ey).trans
    (real.tree_read address' ex' ey').symm

/-- Node-model bits depend only on the two enumerated points. -/
theoremₛ Lcrt_tree_real_d.model_bit_invariant_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j i' j' k k' x y : M.Domain}
    (address : Lcrt_address_d Code (tag 2) i j k)
    (address' : Lcrt_address_d Code (tag 2) i' j' k')
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E)
    (ex' : Rd_entry_d i' x E) (ey' : Rd_entry_d j' y E) :
    M.mem k C ↔ M.mem k' C :=
  (real.model_read address ex ey).trans
    (real.model_read address' ex' ey').symm

/-- Edge-map bits depend only on the two enumerated points. -/
theoremₛ Lcrt_tree_real_d.map_bit_invariant_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j i' j' k k' x y : M.Domain}
    (address : Lcrt_address_d Code (tag 3) i j k)
    (address' : Lcrt_address_d Code (tag 3) i' j' k')
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E)
    (ex' : Rd_entry_d i' x E) (ey' : Rd_entry_d j' y E) :
    M.mem k C ↔ M.mem k' C :=
  (real.map_read address ex ey).trans
    (real.map_read address' ex' ey').symm

/-- Height-order bits depend only on the two enumerated points. -/
theoremₛ Lcrt_tree_real_d.height_bit_invariant_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j i' j' k k' x y : M.Domain}
    (address : Lcrt_address_d Code (tag 4) i j k)
    (address' : Lcrt_address_d Code (tag 4) i' j' k')
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E)
    (ex' : Rd_entry_d i' x E) (ey' : Rd_entry_d j' y E) :
    M.mem k C ↔ M.mem k' C :=
  (real.height_read address ex ey).trans
    (real.height_read address' ex' ey').symm

/-- A schedule of actual stages.  The first clause says that the schedule is
increasing in the decoded tree.  The second says that the stage scheduled at
`a` lies above the point enumerated at `a`. -/
structure Lcrt_stage_schedule_d (ω H E T S : M.Domain) : Prop where
  function : Fn0_d ω H S
  increasing : ∀ a b d e, M.mem a ω → M.mem b ω → M.mem a b →
    Rd_entry_d a d S → Rd_entry_d b e S → Rd_entry_d d e T
  above : ∀ a d e, M.mem a ω → Rd_entry_d a d E → Rd_entry_d a e S →
    Rd_entry_d d e T

/-- Canonical least-index readback for every finite cofinal-stage test. -/
theoremₛ lcrt_finite_stage_tests_of_schedule_l
    {ω U H T Q G E W Code C S : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (stages : M.MemberSubset H U)
    (schedule : Lcrt_stage_schedule_d ω H E T S) :
    ∃ Idx, Fn0_d ω ω Idx ∧
      (∀ a i d, Rd_entry_d a i Idx → Rd_entry_d a d S →
        ∀ j, M.mem j ω → Rd_entry_d j d E → i = j ∨ M.mem i j) ∧
      (∀ a i x, Rd_entry_d a i Idx → Rd_entry_d i x E → M.mem x H) ∧
      ∀ n, M.mem n ω → Lcrt_finite_stage_tests_d n ω H E Code C Idx tag := by
  obtain_dep ⟨Sel, least⟩ :=
    lcrt_least_index_exists_l Z hw real.enumeration real.onto
  obtainₛ Idx, raw, read := ⟪a ∈ ω ↦ i ∈ ω |
    ∃ d, rd_entry0_sat_l(a, d, S) ∧ rd_entry0_sat_l(d, i, Sel) ∧ rd_entry0_sat_l(i, d, E)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a ha
    obtain_dep ⟨d, hdH, had⟩ := schedule.function.2.1 a ha
    obtain_dep ⟨i, _, hdi⟩ := least.function.2.1 d (stages d hdH)
    exact ⟨i, d, had, hdi, least.value d i hdi⟩
  case unique =>
    intro a ha i j hi hj
    obtain_dep ⟨d, had, hdi, hid⟩ := hi
    obtain_dep ⟨e, hae, hej, hje⟩ := hj
    have de : d = e := (fn0_function_l (ZF.modelsKP Z) schedule.function).1.2 a d e had hae
    subst e
    exact (fn0_function_l (ZF.modelsKP Z) least.function).1.2 d i j hdi hej
  case bound =>
    intro a i ha hi
    obtain_dep ⟨d, _, hdi, _⟩ := hi
    exact (least.function.bound_l hdi).2
  have idxFn : Fn0_d ω ω Idx := fn0_of_function_l (ZF.modelsKP Z) raw
  have idx_spec a i : Rd_entry_d a i Idx ↔ M.mem a ω ∧
      ∃ d, Rd_entry_d a d S ∧ Rd_entry_d d i Sel ∧ Rd_entry_d i d E := by
    exact read a i
  have idx_least a i d (hai : Rd_entry_d a i Idx) (had : Rd_entry_d a d S)
      j (hj : M.mem j ω) (hjd : Rd_entry_d j d E) : i = j ∨ M.mem i j := by
    obtain_dep ⟨_, e, hae, hei, _⟩ := (idx_spec a i).mp hai
    have ed : e = d := (fn0_function_l (ZF.modelsKP Z) schedule.function).1.2 a e d hae had
    have hdi : Rd_entry_d d i Sel := by
      rw [← ed]
      exact hei
    have hje : Rd_entry_d j e E := by
      rw [ed]
      exact hjd
    have hjd' : Rd_entry_d j d E := by
      simpa only [ed] using hje
    exact least.least d i hdi j hj hjd'
  have selected a i x (hai : Rd_entry_d a i Idx) (hix : Rd_entry_d i x E) :
      M.mem x H := by
    obtain_dep ⟨_, d, had, _, hid⟩ := (idx_spec a i).mp hai
    have hdx : d = x := (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 i d x hid hix
    exact hdx ▸ (schedule.function.bound_l had).2
  refine ⟨Idx, idxFn, idx_least, selected, ?_⟩
  intro n hn
  constructor
  · intro a b i j x y ha hb hab hai hbj hix hjy
    obtain_dep ⟨haω, d, had, hdi, hid⟩ := (idx_spec a i).mp hai
    obtain_dep ⟨hbω, e, hbe, hej, hje⟩ := (idx_spec b j).mp hbj
    have hdx : d = x := (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 i d x hid hix
    have hey : e = y := (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 j e y hje hjy
    have edge : Rd_entry_d x y T := by
      have h := schedule.increasing a b d e haω hbω hab had hbe
      simpa only [hdx, hey] using h
    obtain_dep ⟨k, hk, address⟩ := real.numbering.address_l Z (real.tag_mem 1)
      (idxFn.bound_l hai).2 (idxFn.bound_l hbj).2
    exact ⟨hix, hjy, k, hk, address, (real.tree_read address hix hjy).mpr edge⟩
  · intro a j d x ha hdH had haj hjx
    have haω := hw.transitive (ZF.modelsKP Z) n hn a ha
    obtain_dep ⟨_, e, hae, hej, hje⟩ := (idx_spec a j).mp haj
    have hex : e = x := (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 j e x hje hjx
    have edge : Rd_entry_d d x T := by
      have h := schedule.above a d e haω had hae
      simpa only [hex] using h
    obtain_dep ⟨k, hk, address⟩ := real.numbering.address_l Z (real.tag_mem 1)
      haω (idxFn.bound_l haj).2
    exact ⟨had, hjx, k, hk, address, (real.tree_read address had hjx).mpr edge⟩

/-- The existing cofinal-stage consumer, fed by the canonical schedule index. -/
theoremₛ lcrt_predecessor_branch_of_schedule_l
    {ω U H T Q G E W Code C S : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (omegaLimit : M.IsLimitOrdinal ω)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d H T)
    (stages : M.MemberSubset H U)
    (schedule : Lcrt_stage_schedule_d ω H E T S) :
    ∃ Idx B, Fn0_d ω ω Idx ∧ It_branch_d H T B ∧
      ∀ p, M.mem p B ↔ Lcrt_stage_predecessor_d ω Idx E T p := by
  obtain_dep ⟨Idx, idxFn, _, selected, tests⟩ :=
    lcrt_finite_stage_tests_of_schedule_l Z hw real stages schedule
  obtain_dep ⟨B, branch, predecessor⟩ :=
    lcrt_predecessor_branch_of_finite_tests_l Z omegaLimit real order stages
      idxFn selected tests
  exact ⟨Idx, B, idxFn, branch, predecessor⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

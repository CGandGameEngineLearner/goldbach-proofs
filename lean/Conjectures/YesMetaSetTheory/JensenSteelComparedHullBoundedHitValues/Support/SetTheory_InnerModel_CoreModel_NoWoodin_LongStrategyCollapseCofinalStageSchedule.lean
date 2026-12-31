import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseTaggedTreeDecode
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Lcrt_stage_cover_index_d / lcrt_stage_cover_index_m
    (ω E S T a b) in M :=
  ⟪b ∈ ω ∧ ∃ x z, rd_entry0_sat_l(a, x, E) ∧
    rd_entry0_sat_l(b, z, S) ∧ rd_entry0_sat_l(x, z, T) ∧
    ∀ c ∈ ω, ∀ w, rd_entry0_sat_l(c, w, S) → rd_entry0_sat_l(x, w, T) →
      esp_eq(b, c) ∨ b ∈ c⟫

include Z

theoremₛ Lcrt_stage_cover_index_d.unique_l
    {ω U E S T a b c : M.Domain} (hw : M.IsOmega ω)
    (e : Fn0_d ω U E)
    (hb : Lcrt_stage_cover_index_d ω E S T a b)
    (hc : Lcrt_stage_cover_index_d ω E S T a c) : b = c := by
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  obtain_dep ⟨hbω, x, z, hax, hbz, hxz, hbmin⟩ := hb
  obtain_dep ⟨hcω, y, w, hay, hcw, hyw, hcmin⟩ := hc
  have hxy : x = y := (fn0_function_l K e).1.2 a x y hax hay
  subst y
  have leastUnique {b c x : M.Domain}
      (hbω : M.mem b ω) (hcω : M.mem c ω)
      (hb : ∃ z, Rd_entry_d b z S ∧ Rd_entry_d x z T)
      (hc : ∃ z, Rd_entry_d c z S ∧ Rd_entry_d x z T)
      (hminb : ∀ d, M.mem d ω → ∀ w, Rd_entry_d d w S → Rd_entry_d x w T →
        b = d ∨ M.mem b d)
      (hminc : ∀ d, M.mem d ω → ∀ w, Rd_entry_d d w S → Rd_entry_d x w T →
        c = d ∨ M.mem c d) : b = c := by
    rcases ow.compare_eq_l Z.1 hbω hcω with hbc | hbc | hcb
    · exact hbc
    · obtain_dep ⟨z, hbz, hxz⟩ := hb
      rcases hminc b hbω z hbz hxz with hcb | hcb
      · exact hcb.symm
      · have hbb := (ow.mem hbω).transitive c hcb b hbc
        exact (ow.wellOrder.linear.irrefl b hbω hbb).elim
    · obtain_dep ⟨z, hcz, hxz⟩ := hc
      rcases hminb c hcω z hcz hxz with hbc | hbc
      · exact hbc
      · have hcc := (ow.mem hcω).transitive b hbc c hcb
        exact (ow.wellOrder.linear.irrefl c hcω hcc).elim
  exact leastUnique hbω hcω ⟨z, hbz, hxz⟩ ⟨w, hcw, hyw⟩ hbmin hcmin

theoremₛ lcrt_stage_cover_index_exists_l
    {ω U E S T : M.Domain} (hw : M.IsOmega ω)
    (e : Fn0_d ω U E)
    (covered : ∀ a x, M.mem a ω → Rd_entry_d a x E →
      ∃ b z, M.mem b ω ∧ Rd_entry_d b z S ∧ Rd_entry_d x z T) :
    ∀ a, M.mem a ω → ∃ b, Lcrt_stage_cover_index_d ω E S T a b := by
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  intro a ha
  obtain_dep ⟨x, _, hax⟩ := e.2.1 a ha
  obtain_dep ⟨b, z, hbω, hbz, hxz⟩ := covered a x ha hax
  obtainₛ A, readA :=
    ⟪c ∈ ω | ∃ w, rd_entry0_sat_l(c, w, S) ∧ rd_entry0_sat_l(x, w, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have subA : M.MemberSubset A ω := fun c hc => ((readA c).mp hc).1
  obtain_dep ⟨lo, hlo, hleast⟩ :=
    ow.least_eq_l Z.1 subA ⟨b, (readA b).mpr ⟨hbω, z, hbz, hxz⟩⟩
  obtain_dep ⟨hloω, w, hlw, hxw⟩ := (readA lo).mp hlo
  have hleast' : ∀ c, M.mem c ω → ∀ v, Rd_entry_d c v S → Rd_entry_d x v T →
      lo = c ∨ M.mem lo c :=
    fun c hc v hcv hxv => hleast c ((readA c).mpr ⟨hc, v, hcv, hxv⟩)
  exact ⟨lo, hloω, x, w, hax, hlw, hxw, hleast'⟩

theoremₛ lcrt_stage_cover_index_graph_l
    {ω U E S T : M.Domain} (hw : M.IsOmega ω)
    (e : Fn0_d ω U E)
    (covered : ∀ a x, M.mem a ω → Rd_entry_d a x E →
      ∃ b z, M.mem b ω ∧ Rd_entry_d b z S ∧ Rd_entry_d x z T) :
    ∃ B, Fn0_d ω ω B ∧
      ∀ a b, Rd_entry_d a b B ↔
        M.mem a ω ∧ Lcrt_stage_cover_index_d ω E S T a b := by
  obtainₛ B, raw, read :=
    ⟪a ∈ ω ↦ b ∈ ω | lcrt_stage_cover_index_sat_l(ω, E, S, T, a, b)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    exact lcrt_stage_cover_index_exists_l Z hw e covered
  case unique =>
    intro a ha b c hb hc
    exact Lcrt_stage_cover_index_d.unique_l Z hw e hb hc
  case bound =>
    intro a b ha hb
    exact hb.1
  exact ⟨B, fn0_of_function_l (ZF.modelsKP Z) raw, read⟩

omit Z

set_predicate Lcrt_stage_schedule_index_d / lcrt_stage_schedule_index_m
    (ω B a m) in M :=
  ⟪m ∈ ω ∧
    (esp_eq(m, a) ∨ ∃ k, (esp_eq(k, a) ∨ k ∈ a) ∧ rd_entry0_sat_l(k, m, B)) ∧
    ∀ x, (esp_eq(x, a) ∨ ∃ k, (esp_eq(k, a) ∨ k ∈ a) ∧
      rd_entry0_sat_l(k, x, B)) → esp_eq(x, m) ∨ x ∈ m⟫

include Z

theoremₛ Lcrt_stage_schedule_index_d.unique_l
    {ω B a m n : M.Domain} (hw : M.IsOmega ω)
    (hm : Lcrt_stage_schedule_index_d ω B a m)
    (hn : Lcrt_stage_schedule_index_d ω B a n) : m = n := by
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  rcases hn.2.2 m hm.2.1 with hnm | hnm
  · exact hnm
  · rcases hm.2.2 n hn.2.1 with hmn | hmn
    · exact hmn.symm
    · have hmm := (ow.mem hm.1).transitive n hmn m hnm
      exact (ow.wellOrder.linear.irrefl m hm.1 hmm).elim

theoremₛ lcrt_stage_schedule_index_exists_l
    {ω B : M.Domain} (hw : M.IsOmega ω) (Bfn : Fn0_d ω ω B) :
    ∀ a, M.mem a ω → ∃ m, Lcrt_stage_schedule_index_d ω B a m := by
  intro a ha
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  obtain_dep ⟨Indices, inserted⟩ := KP.exists_insert K a a
  have indexMem {i : M.Domain} (hi : M.mem i Indices) : M.mem i ω :=
    ((inserted i).mp hi).elim (hw.transitive K a ha i) (fun eq => eq.symm ▸ ha)
  have finiteA : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω a :=
    ⟨a, ha, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)⟩
  have finiteIndices : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Indices := ZF.finite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw finiteA inserted
  obtainₛ Values, readValues :=
    ⟪x ∈ ω | ∃ k ∈ Indices, rd_entry0_sat_l(k, x, B)⟫ using (kp_pair_l (ZF.modelsKP Z))
  let φ : BinarySchema 1 :=
    { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  have sat i v : φ.denote ρ i v ↔ Rd_entry_d i v B :=
    readₛ rd_entry0_sat_l Z.1 ..
  have readValues' (v : M.Domain) : M.mem v Values ↔
      ∃ i, M.mem i Indices ∧ φ.denote ρ i v := by
    constructor
    · intro hv
      obtain_dep ⟨_, i, hi, hiv⟩ := (readValues v).mp hv
      exact ⟨i, hi, (sat i v).mpr hiv⟩
    · rintro ⟨i, hi, hiv⟩
      have hiv' := (sat i v).mp hiv
      exact (readValues v).mpr ⟨(Bfn.bound_l hiv').2, i, hi, hiv'⟩
  have finiteValues : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Values :=
    ZF.finite_defined_image_l (kp_pair_l (ZF.modelsKP Z)) Z hw finiteIndices φ ρ
      (fun i hi => by
        obtain_dep ⟨v, _, edge⟩ := Bfn.2.1 i (indexMem hi)
        exact ⟨v, (sat i v).mpr edge⟩)
      (fun i _ v w hv hwv => (fn0_function_l K Bfn).1.2 i v w
        ((sat i v).mp hv) ((sat i w).mp hwv))
      readValues'
  obtain_dep ⟨Domain, readDomain⟩ := KP.exists_insert K Values a
  have domainMem {x : M.Domain} (hx : M.mem x Domain) : M.mem x ω :=
    ((readDomain x).mp hx).elim (fun hxv => ((readValues x).mp hxv).1)
      (fun eq => eq.symm ▸ ha)
  have finiteDomain : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Domain :=
    ZF.finite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw finiteValues readDomain
  have inDomain {x : M.Domain}
      (hx : x = a ∨ ∃ k, (k = a ∨ M.mem k a) ∧ Rd_entry_d k x B) :
      M.mem x Domain := by
    rcases hx with rfl | ⟨k, hka, hkx⟩
    · exact (readDomain _).mpr (Or.inr rfl)
    · have hkIndices : M.mem k Indices :=
        (inserted k).mpr (hka.elim Or.inr Or.inl)
      exact (readDomain x).mpr (Or.inl
        ((readValues x).mpr ⟨(Bfn.bound_l hkx).2, k, hkIndices, hkx⟩))
  have domainSpec {x : M.Domain} (hx : M.mem x Domain) :
      x = a ∨ ∃ k, (k = a ∨ M.mem k a) ∧ Rd_entry_d k x B := by
    rcases (readDomain x).mp hx with hxValues | eq
    · obtain_dep ⟨_, k, hk, hkx⟩ := (readValues x).mp hxValues
      exact Or.inr ⟨k, ((inserted k).mp hk).elim Or.inr Or.inl, hkx⟩
    · exact Or.inl eq
  obtain_dep ⟨m, hmDomain, hmax⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z hw ow finiteDomain
    (fun _ => domainMem) ⟨a, (readDomain _).mpr (Or.inr rfl)⟩
  exact ⟨m, domainMem hmDomain, domainSpec hmDomain,
    fun x hx => (hmax x (inDomain hx)).elim Or.inr Or.inl⟩

theoremₛ lcrt_stage_schedule_index_graph_l
    {ω B : M.Domain} (hw : M.IsOmega ω) (Bfn : Fn0_d ω ω B) :
    ∃ Index, Fn0_d ω ω Index ∧
      ∀ a m, Rd_entry_d a m Index ↔
        M.mem a ω ∧ Lcrt_stage_schedule_index_d ω B a m := by
  obtainₛ Index, raw, read :=
    ⟪a ∈ ω ↦ m ∈ ω | lcrt_stage_schedule_index_sat_l(ω, B, a, m)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    exact lcrt_stage_schedule_index_exists_l Z hw Bfn
  case unique =>
    intro a ha m n hm hn
    exact Lcrt_stage_schedule_index_d.unique_l Z hw hm hn
  case bound =>
    intro a m ha hm
    exact hm.1
  exact ⟨Index, fn0_of_function_l (ZF.modelsKP Z) raw, read⟩

theoremₛ Lcrt_stage_schedule_index_d.mono_l
    {ω B a b m n : M.Domain} (hw : M.IsOmega ω)
    (hm : Lcrt_stage_schedule_index_d ω B a m)
    (hn : Lcrt_stage_schedule_index_d ω B b n)
    (hab : M.mem a b) : m = n ∨ M.mem m n := by
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  have hbn := hn.2.2 b (Or.inl rfl)
  have hbω : M.mem b ω :=
    hbn.elim (fun eq => eq.symm ▸ hn.1) (ow.transitive n hn.1 b)
  rcases hm.2.1 with hma | ⟨k, hka, hkm⟩
  · subst m
    rcases hbn with hbn | hbn
    · exact Or.inr (hbn ▸ hab)
    · exact Or.inr ((ow.mem hn.1).transitive b hbn a hab)
  · have hkb : M.mem k b := hka.elim
      (fun eq => eq.symm ▸ hab)
      ((ow.mem hbω).transitive a hab k)
    exact hn.2.2 m (Or.inr ⟨k, Or.inr hkb, hkm⟩)

theoremₛ lcrt_cofinal_stage_schedule_l
    {ω U H T Q G E W Code C S : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d H T)
    (stageEnum : Fn0_d ω H S)
    (orderedStages : ∀ a b x y, M.mem a b →
      Rd_entry_d a x S → Rd_entry_d b y S → Rd_entry_d x y T)
    (covered : ∀ a x, M.mem a ω → Rd_entry_d a x E →
      ∃ b z, M.mem b ω ∧ Rd_entry_d b z S ∧ Rd_entry_d x z T)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) S ω U) :
    ∃ Index Schedule, Fn0_d ω ω Index ∧
      Lcrt_stage_schedule_d ω H E T Schedule ∧
      (∀ a y, Rd_entry_d a y Schedule ↔
        M.mem a ω ∧ ∃ m, Rd_entry_d a m Index ∧ Rd_entry_d m y S) ∧
      ∀ x, M.mem x U → ∃ a y, M.mem a ω ∧ Rd_entry_d a y Schedule ∧ M.mem x y := by
  let K := ZF.modelsKP Z
  have pairEntry (x y f : M.Domain) : Rd_entry_d x y f ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f := by
    let ρ : Env M 3 := ⟨fun i => [x, y, f].get i, fun _ => x⟩
    exact (rd_entry_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      (Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP Z)) ρ (.bound 0) (.bound 1) (.bound 2))
  obtain_dep ⟨Cover, coverFn, coverRead⟩ :=
    lcrt_stage_cover_index_graph_l Z hw real.enumeration covered
  obtain_dep ⟨Index, indexFn, indexRead⟩ :=
    lcrt_stage_schedule_index_graph_l Z hw coverFn
  obtainₛ Schedule, raw, readSchedule :=
    ⟪a ∈ ω ↦ y ∈ H | ∃ m, rd_entry0_sat_l(a, m, Index) ∧
      rd_entry0_sat_l(m, y, S)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a ha
    obtain_dep ⟨m, _, ham⟩ := indexFn.2.1 a ha
    obtain_dep ⟨y, _, hmy⟩ := stageEnum.2.1 m (indexFn.bound_l ham).2
    exact ⟨y, m, ham, hmy⟩
  case unique =>
    intro a ha y z hy hz
    obtain_dep ⟨m, ham, hmy⟩ := hy
    obtain_dep ⟨n, han, hnz⟩ := hz
    have hmn : m = n := (fn0_function_l K indexFn).1.2 a m n ham han
    subst n
    exact (fn0_function_l K stageEnum).1.2 m y z hmy hnz
  case bound =>
    intro a y ha hy
    obtain_dep ⟨m, _, hmy⟩ := hy
    exact (stageEnum.bound_l hmy).2
  have scheduleFn : Fn0_d ω H Schedule :=
    fn0_of_function_l K raw
  have increasing : ∀ a b d e, M.mem a ω → M.mem b ω → M.mem a b →
      Rd_entry_d a d Schedule → Rd_entry_d b e Schedule → Rd_entry_d d e T := by
    intro a b d e ha hb hab had hbe
    obtain_dep ⟨_, m, ham, hmd⟩ := (readSchedule a d).mp had
    obtain_dep ⟨_, n, hbn, hne⟩ := (readSchedule b e).mp hbe
    have hmn : m = n ∨ M.mem m n :=
      Lcrt_stage_schedule_index_d.mono_l Z hw
        (((indexRead a m).mp ham).2) (((indexRead b n).mp hbn).2) hab
    rcases hmn with rfl | hmn
    · have same := (fn0_function_l K stageEnum).1.2 m d e hmd hne
      exact same ▸ order.refl d (stageEnum.bound_l hmd).2
    · exact orderedStages m n d e hmn hmd hne
  have above : ∀ a d e, M.mem a ω → Rd_entry_d a d E →
      Rd_entry_d a e Schedule → Rd_entry_d d e T := by
    intro a d e ha had hae
    obtain_dep ⟨_, m, ham, hme⟩ := (readSchedule a e).mp hae
    obtain_dep ⟨b, _, hab⟩ := coverFn.2.1 a ha
    obtain_dep ⟨_, hbω, x, z, hax, hbz, hxz, _⟩ := (coverRead a b).mp hab
    have hdx : d = x := (fn0_function_l K real.enumeration).1.2 a d x had hax
    subst d
    have hbm : b = m ∨ M.mem b m :=
      (((indexRead a m).mp ham).2).2.2 b (Or.inr ⟨a, Or.inl rfl, hab⟩)
    have hze : Rd_entry_d z e T := by
      rcases hbm with rfl | hbm
      · have same := (fn0_function_l K stageEnum).1.2 b z e hbz hme
        exact same ▸ order.refl z (stageEnum.bound_l hbz).2
      · exact orderedStages b m z e hbm hbz hme
    exact order.trans x z e hxz hze
  have scheduleCofinal : ∀ x, M.mem x U →
      ∃ a y, M.mem a ω ∧ Rd_entry_d a y Schedule ∧ M.mem x y := by
    intro x hx
    obtain_dep ⟨range, hrange, hunion⟩ := cofinal.isLimit.2.2
    obtain_dep ⟨z, hzrange, hxz⟩ := (hunion x).mp hx
    obtain_dep ⟨b, hbz⟩ := (hrange z).mp hzrange
    have hbω : M.mem b ω :=
      (cofinal.isIncreasing.1.1.2.2 b).mpr ⟨z, hbz⟩
    have hbz' : Rd_entry_d b z S := (pairEntry b z S).mpr hbz
    obtain_dep ⟨y, _, hby⟩ := scheduleFn.2.1 b hbω
    obtain_dep ⟨_, m, hbm, hmy⟩ := (readSchedule b y).mp hby
    have hbSpec := ((indexRead b m).mp hbm).2
    have hbmle : b = m ∨ M.mem b m := hbSpec.2.2 b (Or.inl rfl)
    have hzy : z = y ∨ M.mem z y := by
      rcases hbmle with rfl | hbmle
      · exact Or.inl ((fn0_function_l K stageEnum).1.2 b z y hbz' hmy)
      · exact Or.inr (cofinal.isIncreasing.2 b hbω m (indexFn.bound_l hbm).2
          hbmle z y ((pairEntry b z S).mpr hbz') ((pairEntry m y S).mpr hmy))
    refine ⟨b, y, hbω, hby, ?_⟩
    rcases hzy with rfl | hzy
    · exact hxz
    · exact (order.ordinal.mem (scheduleFn.bound_l hby).2).transitive z hzy x hxz
  exact ⟨Index, Schedule, indexFn, ⟨scheduleFn, increasing, above⟩,
    readSchedule, scheduleCofinal⟩

theoremₛ lcrt_predecessor_branch_of_cofinal_stages_l
    {ω U H T Q G E W Code C S : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (omegaLimit : M.IsLimitOrdinal ω)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d H T)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H S)
    (orderedStages : ∀ a b x y, M.mem a b →
      Rd_entry_d a x S → Rd_entry_d b y S → Rd_entry_d x y T)
    (covered : ∀ a x, M.mem a ω → Rd_entry_d a x E →
      ∃ b z, M.mem b ω ∧ Rd_entry_d b z S ∧ Rd_entry_d x z T)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) S ω U) :
    ∃ Schedule Idx B, Lcrt_stage_schedule_d ω H E T Schedule ∧
      Fn0_d ω ω Idx ∧ It_branch_d H T B ∧
      ∀ p, M.mem p B ↔ Lcrt_stage_predecessor_d ω Idx E T p := by
  obtain_dep ⟨Index, Schedule, indexFn, schedule, _, _⟩ :=
    lcrt_cofinal_stage_schedule_l Z hw real order stageEnum orderedStages covered cofinal
  obtain_dep ⟨Idx, B, idxFn, branch, predecessor⟩ :=
    lcrt_predecessor_branch_of_schedule_l Z hw omegaLimit real order stages schedule
  exact ⟨Schedule, Idx, B, schedule, idxFn, branch, predecessor⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

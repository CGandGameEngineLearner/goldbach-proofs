import YesMetaZFC.SetTheory.LargeCardinal.Extender.SeedCollapse

/-! # 原根中由局部幂集小性产生的前缀代表

将每个局部单射倒置到原单坐标测试空间与相对幂集的乘积中。
原函数池收纳这些有界关系。两次源内统一化给相对幂集的每个元素指定
一个代表。两个代表在同一坐标取同一值时，原子集在相应前缀上相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 输入只指定每个真初段各自的原根内单射。 -/
noncomputable def Js_short_prefix_small_d (X ν : M.Domain) : Prop :=
  ∀ t, M.mem t ν → ∃ P f, Source_d X t P ∧ M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f P ν

structure Js_short_prefix_codes_d (ν D p powerν G codes : M.Domain) : Prop where
  function : Fn0_d powerν G codes
  row : ∀ U f, Rd_entry_d U f codes → Fn0_d D ν f
  agreement : ∀ U V f g s t y ξ, Rd_entry_d U f codes → Rd_entry_d V g codes →
    Rd_entry_d s t p → Rd_entry_d s y f → Rd_entry_d s y g → M.mem ξ t →
      (M.mem ξ U ↔ M.mem ξ V)

private set_predicate Js_short_prefix_intersection_d / js_short_prefix_intersection_m (t U V) in M :=
  ⟪V ⊆ t ∧ V ⊆ U ∧ ∀ ξ ∈ t, ξ ∈ U → ξ ∈ V⟫

private theoremₛ js_short_prefix_intersection_delta_l {n} (t U V : Term n) :
    (js_short_prefix_intersection_m t U V).IsDelta0 :=
  .conj (.atom ..) (.conj (.atom ..) (.forallMem _ (.imp (.mem ..) (.mem ..))))

variable (ext : Extensional M) in
private set_predicate Js_short_prefix_graph_d / js_short_prefix_graph_m (P D t H) in M using ext :=
  ⟪(∀ U ∈ P, U ⊆ t → ∃ s ∈ D, rd_entry0_sat_l(s, U, H)) ∧
    ∀ s ∈ D, ∀ U ∈ P, ∀ V ∈ P,
      rd_entry0_sat_l(s, U, H) → rd_entry0_sat_l(s, V, H) →
        Formula.satisfies_extensionalEq_iff_eq(U, V)⟫

private theoremₛ js_short_prefix_graph_delta_l {n} (P D t H : Term n) :
    (js_short_prefix_graph_m P D t H).IsDelta0 :=
  .conj (.forallMem _ (.imp (.atom ..) (.existsMem _ (rd_entry0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom ..))))))

private set_predicate Js_short_prefix_point_d / js_short_prefix_point_m (ν D P G p table U s y) in M :=
  ⟪∃ t ∈ ν, ∃ H ∈ G, ∃ V ∈ P, ∃ w ∈ D,
    rd_entry0_sat_l(s, t, p) ∧ rd_entry0_sat_l(t, H, table) ∧
      Js_short_prefix_intersection_d(t, U, V) ∧
      rd_entry0_sat_l(w, V, H) ∧ rd_entry0_sat_l(w, y, p)⟫

private theoremₛ js_short_prefix_point_delta_l {n} (ν D P G p table U s y : Term n) :
    (js_short_prefix_point_m ν D P G p table U s y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (js_short_prefix_intersection_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

private set_predicate Js_short_prefix_row_d / js_short_prefix_row_m (ν D P G p table U f) in M :=
  ⟪fn0_sat_l(D, ν, f) ∧ ∀ s ∈ D, ∀ y ∈ ν, rd_entry0_sat_l(s, y, f) →
    Js_short_prefix_point_d(ν, D, P, G, p, table, U, s, y)⟫

private theoremₛ js_short_prefix_row_delta_l {n} (ν D P G p table U f : Term n) :
    (js_short_prefix_row_m ν D P G p table U f).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (js_short_prefix_point_delta_l ..))))

private theoremₛ js_cover_short_prefix_graph_l
    {ω ν K X R D p powerν Q G t : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (hD : M.mem D X) (hp : M.mem p X) (hpower : M.mem powerν X)
    (power : Source_d X ν powerν)
    (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q K powerν) (pool : Source_d X Q G)
    (subD : M.MemberSubset D K) (projection : Fn0_d D ν p)
    (onto : ∀ y, M.mem y ν → ∃ s, M.mem s D ∧ Rd_entry_d s y p)
    (P : M.Domain) (powerT : Source_d X t P)
    {f : M.Domain} (hf : M.mem f X) (inject : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f P ν) :
    ∃ H, M.mem H G ∧ Js_short_prefix_graph_d powerν D t H := by
  obtain_dep ⟨_, model⟩ := root.code
  let ρ : Env M 3 := ⟨Fin.cases p (Fin.cases f (fun _ => ν)), fun _ => ν⟩
  let φ : BinarySchema 3 := { code := closedₛ (Formula.existsMem (.bound 4)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4)))) }
  have sat s U : φ.denote ρ s U ↔ ∃ y, M.mem y ν ∧ Rd_entry_d s y p ∧ Rd_entry_d U y f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨H, hHX, rel, reads⟩ := sc_relation_source_l Z root.omega root.transitive model root.theory
    φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    ρ (Fin.cases hp (Fin.cases hf (fun _ => root.cardinal_mem))) hD hpower
  have hHG := (pool H).mpr ⟨hHX, fun a ha => by
    obtain_dep ⟨s, U, pair⟩ := rel a ha
    obtain_dep ⟨hs, hU, _⟩ := (reads s U).mp ⟨a, pair, ha⟩
    exact (productQ a).mpr ⟨s, subD s hs, U, hU, pair⟩⟩
  refine ⟨H, hHG, ?_⟩
  refine ⟨?_, ?_⟩
  · intro U hU sub
    have hUP := (powerT U).mpr ⟨((power U).mp hU).1, sub⟩
    obtain_dep ⟨y, hy, hUy⟩ := inject.1.2.2 U hUP
    obtain_dep ⟨s, hs, hsy⟩ := onto y hy
    exact ⟨s, hs, (reads s U).mpr ⟨hs, hU, (sat s U).mpr ⟨y, hy, hsy, hUy⟩⟩⟩
  · intro s hs U hU V hV hsU hsV
    obtain_dep ⟨y, _, hsy, hUy⟩ := (sat s U).mp ((reads s U).mp hsU).2.2
    obtain_dep ⟨z, _, hsz, hVz⟩ := (sat s V).mp ((reads s V).mp hsV).2.2
    have eq := (fn0_function_l (ZF.modelsKP Z) projection).1.2 s z y hsz hsy
    exact inject.2 U V y hUy (eq ▸ hVz)

/-- 从逐段的原根内见证产生同一张前缀代表表。 -/
theoremₛ js_cover_short_prefix_codes_l
    {ω ν K X R n D p powerν Q G : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (hn : M.mem n ω) (space : Ep_space_d ν n D)
    (hp : M.mem p X) (projection : Fn0_d D ν p) (injective : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) p)
    (νTransitive : M.TransitiveSet ν)
    (onto : ∀ y, M.mem y ν → ∃ s, M.mem s D ∧ Rd_entry_d s y p)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν)
    (hG : M.mem G X) (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q K powerν) (pool : Source_d X Q G)
    (localSmall : Js_short_prefix_small_d Z X ν) :
    ∃ codes, M.mem codes X ∧ Js_short_prefix_codes_d ν D p powerν G codes := by
  obtain_dep ⟨_, model⟩ := root.code
  have hD := root.space_mem_l Z hn space
  have subD : M.MemberSubset D K := fun s hs => (root.finite_l (ZF.modelsKP Z) s).mpr
    ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => powerν), fun _ => powerν⟩
  let φ : BinarySchema 2 := { code := closedₛ
    (js_short_prefix_graph_m (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat t H : φ.denote ρ t H ↔ Js_short_prefix_graph_d powerν D t H :=
    readₛ js_short_prefix_graph_sat_l Z.1 ..
  obtain_dep ⟨table, htable, tableFn, selected⟩ := sc_uniform_source_l Z root.omega root.transitive
    model root.theory φ (by
      simp only [schema_read, φ]
      exact js_short_prefix_graph_delta_l ..)
    ρ (Fin.cases hD (fun _ => hpower)) root.cardinal_mem hG (fun t ht => by
      obtain_dep ⟨P, f, powerT, hf, inj⟩ := localSmall t ht
      obtain_dep ⟨H, hH, read⟩ := js_cover_short_prefix_graph_l Z root hD hp hpower power
        productQ pool subD projection onto P powerT hf inj
      exact ⟨H, hH, (sat t H).mpr read⟩)
  have readPrefix t H (entry : Rd_entry_d t H table) : Js_short_prefix_graph_d powerν D t H :=
    (sat t H).mp (selected t H entry)
  have intersection U t (hU : M.mem U powerν) (ht : M.mem t ν) :
      ∃ V, M.mem V powerν ∧ Js_short_prefix_intersection_d t U V := by
    have hUX := ((power U).mp hU).1
    have htX := root.transitive ν root.cardinal_mem t ht
    let η : Env M 1 := ⟨fun _ => U, fun _ => U⟩
    let ψ : UnarySchema 1 := { code := closedₛ (.mem .newest (.bound 1)) }
    obtain_dep ⟨V, hV, reads⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive model root.theory
      ψ (by simp only [schema_read, ψ]; exact .mem ..) η (fun _ => hUX) htX
    have spec x : M.mem x V ↔ M.mem x t ∧ M.mem x U :=
      (reads x).trans (and_congr_right fun _ => readₛ Formula.satisfies_mem_iff ..)
    have subU : M.MemberSubset V U := fun x hx => ((spec x).mp hx).2
    refine ⟨V, (power V).mpr ⟨hV, fun x hx => ((power U).mp hU).2 x (subU x hx)⟩, ?_⟩
    exact ⟨fun x hx => ((spec x).mp hx).1, subU, fun x hx hu => (spec x).mpr ⟨hx, hu⟩⟩
  have rowExists U (hU : M.mem U powerν) : ∃ f, M.mem f G ∧
      Js_short_prefix_row_d ν D powerν G p table U f := by
    let η : Env M 7 := ⟨Fin.cases U (Fin.cases table (Fin.cases p (Fin.cases G
      (Fin.cases powerν (Fin.cases D (fun _ => ν)))))), fun _ => ν⟩
    let ψ : BinarySchema 7 := { code := closedₛ (js_short_prefix_point_m (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
    have reads s y : ψ.denote η s y ↔ Js_short_prefix_point_d ν D powerν G p table U s y :=
      readₛ js_short_prefix_point_sat_l Z.1 ..
    obtain_dep ⟨f, hfX, fn, pick⟩ := sc_uniform_source_l Z root.omega root.transitive model root.theory
      ψ (by
        simp only [schema_read, ψ]
        exact js_short_prefix_point_delta_l ..)
      η (Fin.cases (((power U).mp hU).1) (Fin.cases htable (Fin.cases hp (Fin.cases hG
        (Fin.cases hpower (Fin.cases hD (fun _ => root.cardinal_mem)))))))
      hD root.cardinal_mem (fun s hs => by
        obtain_dep ⟨t, ht, hst⟩ := projection.2.1 s hs
        obtain_dep ⟨H, hH, th⟩ := tableFn.2.1 t ht
        obtain_dep ⟨V, hV, cut⟩ := intersection U t hU ht
        obtain_dep ⟨w, hw, hwV⟩ := (readPrefix t H th).1 V hV cut.1
        obtain_dep ⟨y, hy, hwy⟩ := projection.2.1 w hw
        exact ⟨y, hy, (reads s y).mpr ⟨t, ht, H, hH, V, hV, w, hw, hst, th, cut, hwV, hwy⟩⟩)
    have hfG := (pool f).mpr ⟨hfX, fun a ha => by
      obtain_dep ⟨s, hs, y, hy, pair⟩ := fn.1 a ha
      have hyP := (power y).mpr ⟨root.transitive ν root.cardinal_mem y hy,
        νTransitive y hy⟩
      exact (productQ a).mpr ⟨s, subD s hs, y, hyP, pair⟩⟩
    exact ⟨f, hfG, fn, fun s _ y _ h => (reads s y).mp (pick s y h)⟩
  let η : Env M 6 := ⟨Fin.cases table (Fin.cases p (Fin.cases G (Fin.cases powerν
    (Fin.cases D (fun _ => ν))))), fun _ => ν⟩
  let ψ : BinarySchema 6 := { code := closedₛ (js_short_prefix_row_m (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have readRow U f : ψ.denote η U f ↔ Js_short_prefix_row_d ν D powerν G p table U f :=
    readₛ js_short_prefix_row_sat_l Z.1 ..
  obtain_dep ⟨codes, hcodes, codesFn, rows⟩ := sc_uniform_source_l Z root.omega root.transitive
    model root.theory ψ (by
      simp only [schema_read, ψ]
      exact js_short_prefix_row_delta_l ..)
    η (Fin.cases htable (Fin.cases hp (Fin.cases hG (Fin.cases hpower
      (Fin.cases hD (fun _ => root.cardinal_mem)))))) hpower hG (fun U hU => by
      obtain_dep ⟨f, hf, rf⟩ := rowExists U hU
      exact ⟨f, hf, (readRow U f).mpr rf⟩)
  have row U f (h : Rd_entry_d U f codes) := (readRow U f).mp (rows U f h)
  refine ⟨codes, hcodes, codesFn, fun U f h => (row U f h).1, ?_⟩
  intro U V f g s t y ξ hUf hVg hst hsf hsg hξt
  have rf := row U f hUf
  have rg := row V g hVg
  obtain_dep ⟨t₁, _, H₁, _, U₁, hU₁, w₁, hw₁, hst₁, ht₁, preU, h₁, hw₁y⟩ :=
    rf.2 s (rf.1.bound_l hsf).1 y (rf.1.bound_l hsf).2 hsf
  obtain_dep ⟨t₂, _, H₂, _, V₁, hV₁, w₂, _, hst₂, ht₂, preV, h₂, hw₂y⟩ :=
    rg.2 s (rg.1.bound_l hsg).1 y (rg.1.bound_l hsg).2 hsg
  have e₁ := (fn0_function_l (ZF.modelsKP Z) projection).1.2 s t₁ t hst₁ hst
  have e₂ := (fn0_function_l (ZF.modelsKP Z) projection).1.2 s t₂ t hst₂ hst
  subst t₁ t₂
  have sameH := (fn0_function_l (ZF.modelsKP Z) tableFn).1.2 t H₁ H₂ ht₁ ht₂
  have sameW := injective w₁ w₂ y hw₁y hw₂y
  subst H₂ w₂
  have samePrefix := (readPrefix t H₁ ht₁).2 w₁ hw₁ U₁ hU₁ V₁ hV₁ h₁ h₂
  subst V₁
  exact ⟨fun h => preV.2.1 ξ (preU.2.2 ξ hξt h),
    fun h => preU.2.1 ξ (preV.2.2 ξ hξt h)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

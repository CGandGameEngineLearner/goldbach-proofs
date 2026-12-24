import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix

/-! # Jensen–Steel 4.9 的原扩张子序列比较

较短层的被动序列按 Jensen 索引截断，主动顶行从较长层同一序列在该索引
处读取。比较在原共同坍塌内得到，再沿环境图传输两个有界截取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}}

/-- `A` 记录实际序列 `E` 在 Jensen 索引 `η` 处的行。被动层的该截面为空。 -/
def Js_stack_top_rows_d (E η A : M.Domain) : Prop :=
  ∀ p, M.mem p A ↔ M.mem p E ∧ ∃ κ F, Rd_triple_d p η κ F

/-- 比较记录载体、实际高度、被动序列和同一高度处的主动行。 -/
def Js_stack_sequence_comparison_d (X η P A Y ζ Q B : M.Domain) : Prop :=
  (X = Y ∧ η = ζ ∧ P = Q ∧ A = B) ∨
    (M.mem X Y ∧ M.mem η ζ ∧ Je_seq_passive_cut_d Q η P ∧ Js_stack_top_rows_d Q η A) ∨
    (M.mem Y X ∧ M.mem ζ η ∧ Je_seq_passive_cut_d P ζ Q ∧ Js_stack_top_rows_d P ζ B)

private set_predicate Js_stack_index_bounds_d / js_stack_index0_m (p i) in M
    satisfies js_stack_index0_read_l :=
  ⟪∃ s ∈ p, ∃ q ∈ s, kpair0_sat_l(p, i, q) ∧ ri_valid_sat_l(q)⟫

private theorem js_stack_index_bounds_iff_l {p i : M.Domain} :
    Js_stack_index_bounds_d p i ↔ ∃ κ F, Rd_triple_d p i κ F := by
  constructor
  · rintro ⟨s, _, q, _, hp, κ, F, hq⟩
    exact ⟨κ, F, q, hq, hp⟩
  · rintro ⟨κ, F, q, hq, hp⟩
    obtain_dep ⟨s, hs, qs⟩ := (kpair_union_l M hp q).mpr (Or.inr rfl)
    exact ⟨s, hs, q, qs, hp, κ, F, hq⟩

private theorem js_stack_index0_delta_l {n} (p i : Term n) :
    (js_stack_index0_m p i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ri_valid_delta_l _)))

private set_predicate Js_stack_below_bounds_d / js_stack_below0_m (p η) in M
    satisfies js_stack_below0_read_l :=
  ⟪∃ i ∈ η, js_stack_index0_read_l(p, i)⟫

private theorem js_stack_below0_delta_l {n} (p η : Term n) :
    (js_stack_below0_m p η).IsDelta0 := .existsMem _ (js_stack_index0_delta_l ..)

private theorem js_stack_below_bounds_iff_l {p η : M.Domain} :
    Js_stack_below_bounds_d p η ↔ Je_seq_index_below_d p η := by
  constructor
  · rintro ⟨i, iη, hi⟩
    obtain ⟨κ, F, h⟩ := js_stack_index_bounds_iff_l.mp hi
    exact ⟨i, iη, κ, F, h⟩
  · rintro ⟨i, iη, κ, F, h⟩
    exact ⟨i, iη, js_stack_index_bounds_iff_l.mpr ⟨κ, F, h⟩⟩

private set_predicate Js_stack_passive_bounds_d / js_stack_passive0_m (E η P) in M
    satisfies js_stack_passive0_read_l :=
  ⟪(∀ p ∈ P, p ∈ E ∧ js_stack_below0_read_l(p, η)) ∧
    (∀ p ∈ E, js_stack_below0_read_l(p, η) → p ∈ P)⟫

private theorem js_stack_passive0_delta_l {n} (E η P : Term n) :
    (js_stack_passive0_m E η P).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem _ _) (js_stack_below0_delta_l ..)))
    (.forallMem _ (.imp (js_stack_below0_delta_l ..) (.mem _ _)))

private theorem js_stack_passive0_sat_l (ext : Extensional M) {n}
    (ρ : Env M n) (E η P : Term n) :
    Formula.satisfies ρ (js_stack_passive0_m E η P) ↔
      Je_seq_passive_cut_d (E.eval ρ) (η.eval ρ) (P.eval ρ) := by
  rw [js_stack_passive0_read_l ext, Js_stack_passive_bounds_d, Je_seq_passive_cut_d]
  exact ⟨fun h p =>
    ⟨fun hp => ⟨(h.1 p hp).1, js_stack_below_bounds_iff_l.mp (h.1 p hp).2⟩,
      fun hp => h.2 p hp.1 (js_stack_below_bounds_iff_l.mpr hp.2)⟩,
    fun h => ⟨fun p hp => ⟨((h p).mp hp).1, js_stack_below_bounds_iff_l.mpr ((h p).mp hp).2⟩,
      fun p pe below => (h p).mpr ⟨pe, js_stack_below_bounds_iff_l.mp below⟩⟩⟩

private set_predicate Js_stack_top_bounds_d / js_stack_top0_m (E η A) in M
    satisfies js_stack_top0_read_l :=
  ⟪(∀ p ∈ A, p ∈ E ∧ js_stack_index0_read_l(p, η)) ∧
    (∀ p ∈ E, js_stack_index0_read_l(p, η) → p ∈ A)⟫

private theorem js_stack_top0_delta_l {n} (E η A : Term n) :
    (js_stack_top0_m E η A).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem _ _) (js_stack_index0_delta_l ..)))
    (.forallMem _ (.imp (js_stack_index0_delta_l ..) (.mem _ _)))

private theorem js_stack_top0_sat_l (ext : Extensional M) {n}
    (ρ : Env M n) (E η A : Term n) :
    Formula.satisfies ρ (js_stack_top0_m E η A) ↔
      Js_stack_top_rows_d (E.eval ρ) (η.eval ρ) (A.eval ρ) := by
  rw [js_stack_top0_read_l ext, Js_stack_top_bounds_d, Js_stack_top_rows_d]
  exact ⟨fun h p =>
    ⟨fun hp => ⟨(h.1 p hp).1, js_stack_index_bounds_iff_l.mp (h.1 p hp).2⟩,
      fun hp => h.2 p hp.1 (js_stack_index_bounds_iff_l.mpr hp.2)⟩,
    fun h => ⟨fun p hp => ⟨((h p).mp hp).1, js_stack_index_bounds_iff_l.mpr ((h p).mp hp).2⟩,
      fun p pe index => (h p).mpr ⟨pe, js_stack_index_bounds_iff_l.mp index⟩⟩⟩

/-- 对被动截取再按更低索引截取，逐行得到原序列的同一低段。 -/
theoremₛ js_stack_passive_cut_nested_l {E η ζ P Q : M.Domain}
    (sub : M.MemberSubset η ζ)
    (low : Je_seq_passive_cut_d E η P) (high : Je_seq_passive_cut_d E ζ Q) :
    Je_seq_passive_cut_d Q η P := by
  intro p
  refine (low p).trans (and_congr_left fun h => ?_)
  obtain_dep ⟨i, iη, κ, F, tag⟩ := h
  exact ⟨fun hp => (high p).mpr ⟨hp, i, sub i iη, κ, F, tag⟩, fun hp => ((high p).mp hp).1⟩

/-- 严格较高的被动截取仍含原序列在较低层高度的全部主动顶行。 -/
theoremₛ js_stack_top_rows_of_passive_cut_l {E η ζ A Q : M.Domain}
    (lt : M.mem η ζ)
    (top : Js_stack_top_rows_d E η A) (high : Je_seq_passive_cut_d E ζ Q) :
    Js_stack_top_rows_d Q η A := by
  intro p
  refine (top p).trans (and_congr_left fun h => ?_)
  obtain ⟨κ, F, tag⟩ := h
  exact ⟨fun hp => (high p).mpr ⟨hp, η, lt, κ, F, tag⟩, fun hp => ((high p).mp hp).1⟩

variable (Z : M.Models ZF)

private theoremₛ js_stack_sequence_transport_l {ω H U c d R S j : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    {E E' η η' P P' A A' : M.Domain} (e : Rd_entry_d E E' j) (i : Rd_entry_d η η' j)
    (p : Rd_entry_d P P' j) (a : Rd_entry_d A A' j) :
    (Je_seq_passive_cut_d E η P ↔ Je_seq_passive_cut_d E' η' P') ∧
      (Js_stack_top_rows_d E η A ↔ Js_stack_top_rows_d E' η' A') := by
  let ρ (E η B : M.Domain) : Env M 3 := ⟨Fin.cases E (Fin.cases η (fun _ => B)), fun _ => E⟩
  have passive (D γ B : M.Domain) :
      Formula.satisfies (ρ D γ B) (js_stack_passive0_m (.bound 0) (.bound 1) (.bound 2)) ↔
        Je_seq_passive_cut_d D γ B :=
    js_stack_passive0_sat_l Z.1 (ρ D γ B) (.bound 0) (.bound 1) (.bound 2)
  have top (D γ B : M.Domain) :
      Formula.satisfies (ρ D γ B) (js_stack_top0_m (.bound 0) (.bound 1) (.bound 2)) ↔
        Js_stack_top_rows_d D γ B :=
    js_stack_top0_sat_l Z.1 (ρ D γ B) (.bound 0) (.bound 1) (.bound 2)
  constructor
  · have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu src dst map (n := 3)
      (js_stack_passive0_m (.bound 0) (.bound 1) (.bound 2))
      (js_stack_passive0_m_freeClosed _ _ _ rfl rfl rfl) (js_stack_passive0_delta_l ..)
      (ρ E η P) (ρ E' η' P') (Fin.cases e (Fin.cases i (fun _ => p)))
    exact (passive E η P).symm.trans (transfer.trans (passive E' η' P'))
  · have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu src dst map (n := 3)
      (js_stack_top0_m (.bound 0) (.bound 1) (.bound 2))
      (js_stack_top0_m_freeClosed _ _ _ rfl rfl rfl) (js_stack_top0_delta_l ..)
      (ρ E η A) (ρ E' η' A') (Fin.cases e (Fin.cases i (fun _ => a)))
    exact (top E η A).symm.trans (transfer.trans (top E' η' A'))

/-- 同一共同坍塌内两个候选确为同一 Jensen 序列的原层时，反射实际序列
    初段关系。目标严格初段的主动顶行读作较长候选的被动序列在同一索引的行。 -/
theoremₛ js_stack_compare_sequence_collapse_l
    {ω H U c d R S j E a b X₀ Y₀ η₀ ζ₀ P₀ Q₀ A₀ B₀ X Y η ζ P Q A B : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ox : M.IsOrdinal η₀) (oy : M.IsOrdinal ζ₀)
    (lx : Ja_value_d E a X₀) (ly : Ja_value_d E b Y₀)
    (hx : Ra_height_d η₀ X₀) (hy : Ra_height_d ζ₀ Y₀)
    (xp : Je_seq_passive_cut_d E η₀ P₀) (yp : Je_seq_passive_cut_d E ζ₀ Q₀)
    (xt : Js_stack_top_rows_d E η₀ A₀) (yt : Js_stack_top_rows_d E ζ₀ B₀)
    (xx : Rd_entry_d X₀ X j) (yy : Rd_entry_d Y₀ Y j)
    (he : Rd_entry_d η₀ η j) (hz : Rd_entry_d ζ₀ ζ j)
    (pp : Rd_entry_d P₀ P j) (qq : Rd_entry_d Q₀ Q j)
    (aa : Rd_entry_d A₀ A j) (bb : Rd_entry_d B₀ B j) :
    Js_stack_sequence_comparison_d X η P A Y ζ Q B := by
  have imageEq {V V' v w : M.Domain} (eq : V = V') (f : Rd_entry_d V v j) (g : Rd_entry_d V' w j) :
      v = w := map.1.1.1.2 _ _ _ f (eq.symm ▸ g)
  have proper {i k V W μ ν D L T V' W' μ' ν' D' L' T' : M.Domain}
      (ok : M.IsOrdinal k) (ik : M.mem i k) (lo : Ja_value_d E i V) (hi : Ja_value_d E k W)
      (oμ : M.IsOrdinal μ) (oν : M.IsOrdinal ν)
      (hμ : Ra_height_d μ V) (hν : Ra_height_d ν W)
      (below : Je_seq_passive_cut_d E μ D) (above : Je_seq_passive_cut_d E ν L)
      (top : Js_stack_top_rows_d E μ T)
      (vv : Rd_entry_d V V' j) (ww : Rd_entry_d W W' j)
      (mm : Rd_entry_d μ μ' j) (nn : Rd_entry_d ν ν' j)
      (dd : Rd_entry_d D D' j) (ll : Rd_entry_d L L' j) (tt : Rd_entry_d T T' j) :
      M.mem V' W' ∧ M.mem μ' ν' ∧ Je_seq_passive_cut_d L' μ' D' ∧ Js_stack_top_rows_d L' μ' T' := by
    have vw := ja_value_mem_l (ZF.models_kpi_l Z) ik lo hi
    obtain_dep ⟨s, sW, read⟩ := ja_ordinal_part_l Z ok hi vw
    have eq := Z.1.eq_of_same_members s μ (fun x => (read x).trans (hμ x).symm)
    have μν := (hν μ).mpr ⟨eq ▸ sW, oμ⟩
    obtain ⟨movePassive, moveTop⟩ := js_stack_sequence_transport_l Z hw th tu src dst map ll mm dd tt
    exact ⟨(Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst map vv ww).mp vw,
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst map mm nn).mp μν,
      movePassive.mp (js_stack_passive_cut_nested_l (oν.transitive μ μν) below above),
      moveTop.mp (js_stack_top_rows_of_passive_cut_l μν top above)⟩
  unfold Js_stack_sequence_comparison_d
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with eq | ab | ba
  · subst b
    have carriers := ja_value_unique_l (ZF.models_kpi_l Z) lx ly
    subst Y₀
    have heights := Z.1.eq_of_same_members η₀ ζ₀ (fun x => (hx x).trans (hy x).symm)
    subst ζ₀
    have passive := Z.1.eq_of_same_members P₀ Q₀ (fun p => (xp p).trans (yp p).symm)
    have top := Z.1.eq_of_same_members A₀ B₀ (fun p => (xt p).trans (yt p).symm)
    exact Or.inl ⟨imageEq rfl xx yy, imageEq rfl he hz, imageEq passive pp qq, imageEq top aa bb⟩
  · exact Or.inr (Or.inl (proper ob ab lx ly ox oy hx hy xp yp xt xx yy he hz pp qq aa))
  · exact Or.inr (Or.inr (proper oa ba ly lx oy ox hy hx yp xp yt yy xx hz he qq pp bb))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

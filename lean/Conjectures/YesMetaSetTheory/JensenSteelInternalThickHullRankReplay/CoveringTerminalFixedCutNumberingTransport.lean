import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 固定 κ 以下编号的末端比较

对原编号的逆图使用同一个有界公式。比较图搬运值，并反射标签命中和
第二个值的存在性。目标定义域就是原编号的精确值域，因而可以通过共同
κ 子集进入 `W`。原编号的逆图和目标求值图用于同一个末端对角论证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_terminal_numbering_exists_transport_l
    {S H B C c d V R j : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    {n : Nat} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (images : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    (∃ x, M.mem x S ∧ φ.toUnarySchema.denote ρ x) ↔
      ∃ u, M.mem u H ∧ φ.toUnarySchema.denote η u := by
  obtain ⟨s, hs⟩ := sx.1.2.1
  obtain ⟨t, ht⟩ := sy.1.2.1
  let ρ' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i, map.inject.1.input_mem_of_pairMember (images i)⟩, fun _ => ⟨s, hs⟩⟩
  let η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1) n :=
    ⟨fun i => ⟨η.bound i, map.inject.1.output_mem_of_pairMember (images i)⟩, fun _ => ⟨t, ht⟩⟩
  have read {X A b P : M.Domain} (sp : Spred_d (kp_pair_l (ZF.modelsKP Z)) b X A P) (tr : M.TransitiveSet X)
      (σ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := P) sp.1.2.1) n) (ξ : Env M n)
      (same : ∀ i, (σ.bound i).val = ξ.bound i) :
      Formula.satisfies σ (.existsE (pr_base_m φ.code.erase)) ↔
        ∃ x, M.mem x X ∧ φ.toUnarySchema.denote ξ x := by
    refine (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sp tr σ φ).trans (exists_congr fun x => and_congr_right fun _ => ?_)
    exact (UnarySchema.denote_iff φ.toUnarySchema (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := sp) σ) x).trans
      ((Formula.closed_env_l φ.code.erase φ.code.closed
        (ρ := (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := sp) σ).push x) (η := ξ.push x)
        (funext (Fin.cases rfl same))).trans (UnarySchema.denote_iff φ.toUnarySchema ξ x).symm)
  have transfer := map.source (.existsE (pr_base_m φ.code.erase))
    (pr_base_closed_l _ φ.code.closed) (.existsE (.bounded (.pure φ.delta0))) ρ' η' images
  exact (read sx ts ρ' ρ (fun _ => rfl)).symm.trans
    (transfer.trans (read sy th η' η (fun _ => rfl)))

/-- 分离实际目标求值图和它的定义域。用原比较图反射命中和异值见证，
    使定义域精确读取原图的值域，并使目标图的每一行单值。 -/
theoremₛ js_cover_terminal_fixed_cut_numbering_transport_l
    {ω κ S H B C c d V R j h Y z P W : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ)
    (φ : Delta0BinarySchema n) (ρ : Env M n) (ρS : ∀ i, M.mem (ρ.bound i) S)
    (sourceRead : ∀ a x, M.mem a κ → M.mem x S →
      (φ.toBinarySchema.denote ρ a x ↔ Rd_entry_d x a h))
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (κY : M.mem κ Y) (hHY : M.mem H Y)
    (cover : ∀ A, M.mem A Y → M.MemberSubset A κ → M.mem A W) :
    ∃ A g, M.mem A Y ∧ M.mem A W ∧ M.MemberSubset A κ ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h ∧
      M.mem g Y ∧ Fn0_d A H g ∧
      ∀ a u, Rd_entry_d a u g ↔ ∃ x, Rd_entry_d x a h ∧ Rd_entry_d x u j := by
  have imageExists (i : Fin n) : ∃ u, Rd_entry_d (ρ.bound i) u j := by
    obtain_dep ⟨u, _, edge⟩ := map.inject.1.2.2 (ρ.bound i) (ρS i)
    exact ⟨u, edge⟩
  let η : Env M n := ⟨fun i => Classical.choose (imageExists i), fun _ => H⟩
  have images (i : Fin n) : Rd_entry_d (ρ.bound i) (η.bound i) j :=
    Classical.choose_spec (imageExists i)
  have parameters (i : Fin n) : M.mem (η.bound i) Y :=
    tY H hHY _ (map.inject.1.output_mem_of_pairMember (images i))
  obtain_dep ⟨g, gY, relation, rows⟩ := sc_relation_source_l Z hw tY owner theory
    φ.toBinarySchema φ.delta0 η parameters κY hHY
  have moved {a x u : M.Domain} (xa : Rd_entry_d x a h) (xu : Rd_entry_d x u j) :
      Rd_entry_d a u g := by
    have ha := number.1.output_mem_of_pairMember xa
    have hx := number.1.input_mem_of_pairMember xa
    have hu := map.inject.1.output_mem_of_pairMember xu
    have keep := spred_s1_delta_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx sy map ts th φ.delta0 φ.code.closed
      ((ρ.push a).push x) ((η.push a).push u) (Fin.cases xu (Fin.cases (fixed a ha) images))
    have hs := (BinarySchema.denote_iff φ.toBinarySchema ρ a x).mp ((sourceRead a x ha hx).mpr xa)
    exact (rows a u).mpr ⟨ha, hu, (BinarySchema.denote_iff φ.toBinarySchema η a u).mpr (keep.mp hs)⟩
  let hit : Delta0UnarySchema (n + 1) := { code := φ.code, delta0 := φ.delta0 }
  have sourceHit {a u : M.Domain} (au : Rd_entry_d a u g) :
      ∃ x, M.mem x S ∧ Rd_entry_d x a h := by
    obtain ⟨ha, hu, hvalue⟩ := (rows a u).mp au
    have compare := js_cover_terminal_numbering_exists_transport_l Z sx sy map ts th hit
      (ρ.push a) (η.push a) (Fin.cases (fixed a ha) images)
    have eval (σ : Env M n) x : hit.toUnarySchema.denote (σ.push a) x ↔
        φ.toBinarySchema.denote σ a x :=
      (UnarySchema.denote_iff hit.toUnarySchema (σ.push a) x).trans
        (BinarySchema.denote_iff φ.toBinarySchema σ a x).symm
    obtain_dep ⟨x, hx, value⟩ := compare.mpr ⟨u, hu, (eval η u).mpr hvalue⟩
    exact ⟨x, hx, (sourceRead a x ha hx).mp ((eval ρ x).mp value)⟩
  let slots : Fin (n + 2) → Fin (n + 3) := Fin.cases 0 (Fin.cases 2 (fun i => i.succ.succ.succ))
  let test := φ.code.erase.rename slots
  let equal : Formula 1 (n + 3) := Formula.extensionalEq .newest (.bound 1)
  let matrix : Formula 1 (n + 3) := .conj test (.neg equal)
  have closed : matrix.FreeClosed := ⟨(Definitional.Formula.freeClosed_rename ..).mpr φ.code.closed,
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩⟩
  have delta : matrix.IsDelta0 := .conj (φ.delta0.rename_l slots) (.neg (.atom ..))
  let other : Delta0UnarySchema (n + 2) := {
    code := Definitional.ClosedFormula.of_open matrix closed
    delta0 := delta.of_open_l closed }
  have otherRead (σ : Env M n) a x v : other.toUnarySchema.denote ((σ.push a).push x) v ↔
      φ.toBinarySchema.denote σ a v ∧ v ≠ x := by
    let ξ := ((σ.push a).push x).push v
    have sameBound : (ξ.reindex slots).bound = ((σ.push a).push v).bound :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    have readValue : Formula.satisfies ξ test ↔ φ.toBinarySchema.denote σ a v :=
      (Formula.satisfies_rename ξ slots φ.code.erase).trans
        ((Formula.closed_env_l φ.code.erase φ.code.closed sameBound).trans
          (BinarySchema.denote_iff φ.toBinarySchema σ a v).symm)
    have readUnequal : Formula.satisfies ξ (.neg equal) ↔ v ≠ x :=
      (Formula.satisfies_neg_iff ξ equal).trans
        (not_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ξ .newest (.bound 1)))
    exact (UnarySchema.read_open matrix closed ((σ.push a).push x) v).trans
      ((Formula.satisfies_conj_iff ξ test (.neg equal)).trans (and_congr readValue readUnequal))
  have readGraph a u : Rd_entry_d a u g ↔ ∃ x, Rd_entry_d x a h ∧ Rd_entry_d x u j := by
    refine ⟨fun au => ?_, fun ⟨x, xa, xu⟩ => moved xa xu⟩
    obtain_dep ⟨x, hx, xa⟩ := sourceHit au
    obtain_dep ⟨v, _, xv⟩ := map.inject.1.2.2 x hx
    obtain ⟨ha, hu, hvalue⟩ := (rows a u).mp au
    have compare := js_cover_terminal_numbering_exists_transport_l Z sx sy map ts th other
      ((ρ.push a).push x) ((η.push a).push v) (Fin.cases xv (Fin.cases (fixed a ha) images))
    have eq : u = v := by
      apply Classical.byContradiction
      intro unequal
      obtain_dep ⟨y, hy, opposite⟩ := compare.mpr ⟨u, hu, (otherRead η a v u).mpr ⟨hvalue, unequal⟩⟩
      obtain ⟨value, different⟩ := (otherRead ρ a x y).mp opposite
      exact different (number.2 y x a ((sourceRead a y ha hy).mp value) xa)
    exact ⟨x, xa, eq.symm ▸ xv⟩
  let dom : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  let τ : Env M 2 := ⟨Fin.cases H (fun _ => g), fun _ => κ⟩
  have domRead a : dom.denote τ a ↔ ∃ u, M.mem u H ∧ Rd_entry_d a u g := by
    simp only [dom, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨A, aY, desc⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw tY owner theory dom
    (by simp only [dom, schema_read]; exact .existsMem _ (rd_entry0_delta_l ..))
    τ (Fin.cases hHY (fun _ => gY)) κY
  have domain a : M.mem a A ↔ M.mem a κ ∧ ∃ u, M.mem u H ∧ Rd_entry_d a u g :=
    (desc a).trans (and_congr_right fun _ => domRead a)
  have bound : M.MemberSubset A κ := fun a ha => ((domain a).mp ha).1
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h := by
    intro a
    constructor
    · intro ha
      obtain_dep ⟨_, u, _, au⟩ := (domain a).mp ha
      obtain_dep ⟨x, xa, _⟩ := (readGraph a u).mp au
      exact ⟨x, xa⟩
    · rintro ⟨x, xa⟩
      obtain_dep ⟨u, hu, xu⟩ := map.inject.1.2.2 x (number.1.input_mem_of_pairMember xa)
      exact (domain a).mpr ⟨number.1.output_mem_of_pairMember xa, u, hu, moved xa xu⟩
  refine ⟨A, g, aY, cover A aY bound, bound, range, gY, ⟨?_, ?_, ?_⟩, readGraph⟩
  · intro p hp
    obtain_dep ⟨a, u, pair⟩ := relation p hp
    have au : Rd_entry_d a u g := ⟨p, pair, hp⟩
    obtain ⟨ha, hu, _⟩ := (rows a u).mp au
    exact ⟨a, (domain a).mpr ⟨ha, u, hu, au⟩, u, hu, pair⟩
  · intro a ha
    exact ((domain a).mp ha).2
  · intro a _ u _ v _ au av
    obtain_dep ⟨x, xa, xu⟩ := (readGraph a u).mp au
    obtain_dep ⟨y, ya, yv⟩ := (readGraph a v).mp av
    have eq : y = x := number.2 y x a ya xa
    exact map.inject.1.1.2 x u v xu (eq ▸ yv)

/-- 用搬运所得的实际定义域、原编号的逆图和目标求值代入现有末端对角论证。 -/
theoremₛ js_cover_terminal_finite_from_fixed_cut_numbering_l
    {ω κ K W RW S H B C c d V R j h Y z P T q : M.Domain} {n : Nat}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W RW)
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ)
    (φ : Delta0BinarySchema n) (ρ : Env M n) (ρS : ∀ i, M.mem (ρ.bound i) S)
    (sourceRead : ∀ a x, M.mem a κ → M.mem x S →
      (φ.toBinarySchema.denote ρ a x ↔ Rd_entry_d x a h))
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (κY : M.mem κ Y) (hHY : M.mem H Y)
    (qW : M.mem q W) (qY : M.mem q Y) (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ)
    (pairNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ)
    (cover : ∀ A, M.mem A Y → M.MemberSubset A κ → M.mem A W) :
    ∃ A f, M.mem A W ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h ∧ M.mem S W ∧ M.mem f W ∧
      (∀ a x, Rd_entry_d a x f ↔ Rd_entry_d x a h) ∧
      ∃ D, M.mem D W ∧ M.MemberSubset D κ ∧ ¬ M.mem D S := by
  obtain_dep ⟨A, g, aY, aW, names, range, gY, target, read⟩ :=
    js_cover_terminal_fixed_cut_numbering_transport_l Z root.omega ts th sx sy map
      fixed number φ ρ ρS sourceRead tY owner theory κY hHY cover
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S A := by
    refine ⟨⟨⟨number.1.1, number.1.2.1, ?_⟩, number.2⟩, ?_⟩
    · intro x hx
      obtain_dep ⟨a, _, xa⟩ := number.1.2.2 x hx
      exact ⟨a, (range a).mpr ⟨x, xa⟩, xa⟩
    · intro a ha
      obtain_dep ⟨x, xa⟩ := (range a).mp ha
      exact ⟨x, number.1.input_mem_of_pairMember xa, xa⟩
  obtainₛ f, inverse, graph := ⟪invₛ(h)⟫ via bij
  let ne : Nonempty {x // M.mem x Y} := ⟨⟨H, hHY⟩⟩
  let N := rt_model_l Y ne
  let value : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
  have valueClosed : value.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have valueDelta : value.IsDelta0 := rd_entry0_delta_l ..
  let evaluation : BinarySchema 1 := { code := closedₛ[valueClosed] value }
  let σ : Env N 1 := ⟨fun _ => ⟨g, gY⟩, fun _ => ⟨g, gY⟩⟩
  have sat (a u : N.Domain) : evaluation.denote σ a u ↔ Rd_entry_d a.val u.val g := by
    let ξ := (σ.push a).push u
    exact (BinarySchema.read_open value valueClosed σ a u).trans
      ((rt_model_delta_l tY ne valueDelta ξ).trans
        (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ξ) (.bound 1) .newest (.bound 2)))
  have keep x y u v (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) : M.mem x y ↔ M.mem u v :=
    (map.s0_l (kp_pair_l (ZF.modelsKP Z))).mem_l (ZF.modelsKP Z) sx sy xu yv
  have gFunction := fn0_function_l (ZF.modelsKP Z) target
  obtain ⟨sW, fW, diagonal⟩ := js_cover_terminal_finite_l Z root tY owner theory κY (tY H hHY)
    aY names ts (fn0_of_function_l (ZF.modelsKP Z) inverse.1.1) inverse.2 (fn0_of_function_l (ZF.modelsKP Z) map.inject.1)
    fixed keep qW qY square pairNumber cover evaluation σ
    (fun a u x _ ax xu => (sat a u).mpr ((read a.val u.val).mpr ⟨x, (graph a.val x).mp ax, xu⟩))
    (fun a u v au av => Subtype.ext (gFunction.1.2 a.val u.val v.val ((sat a u).mp au) ((sat a v).mp av)))
  exact ⟨A, f, aW, range, sW, fW, graph, diagonal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

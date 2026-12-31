import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 末端比较搬运真实有限名字的求值

比较图在 κ 以下逐点固定，因而固定相应的内部有限名字。标准参数沿实际
比较图取像。单值性的反例由原 Σ₁ 公式和有界的不等检查共同表达。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 名字的参数顺序为值、有限集、标准参数。 -/
def js_cover_name_env_l {N : Structure.{u}} (v a p : N.Domain) : Env N 3 :=
  ⟨Fin.cases v (Fin.cases a (fun _ => p)), fun _ => p⟩

private theoremₛ js_cover_name_exists_l {N : Structure.{u}} (a p : N.Domain) (φ : Formula 1 3) :
    Formula.satisfies (⟨Fin.cases a (fun _ => p), fun _ => p⟩ : Env N 2) (.existsE φ) ↔
      ∃ x : N.Domain, Formula.satisfies (js_cover_name_env_l (N := N) x a p) φ := by
  let ξ : Env N 2 := ⟨Fin.cases a (fun _ => p), fun _ => p⟩
  refine (Formula.satisfies_exists_iff ξ φ).trans (exists_congr fun x => ?_)
  have same : ξ.push x = js_cover_name_env_l (N := N) x a p := by
    rw [Env.push, js_cover_name_env_l, Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))), rfl⟩
  exact (congrArg (fun ρ => Formula.satisfies ρ φ) same).to_iff

theoremₛ js_cover_terminal_fixed_support_l {ω κ S H B C c V d R j P}
    (hw : M.IsOmega ω) (nat : M.MemberSubset ω κ)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H) (cl : Rd_closed_d S)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (low : M.MemberSubset P κ) : Rd_entry_d P P j := by
  have κS : M.MemberSubset κ S := fun a ha => map.inject.1.input_mem_of_pairMember (fixed a ha)
  obtain ⟨x, hx⟩ := sx.1.2.1
  have pS := rd_finite_mem_l Z hw cl hx fin (fun a ha => κS a (low a ha))
  obtain_dep ⟨Q, _, pq⟩ := map.inject.1.2.2 P pS
  have image := ((map.s0_l (kp_pair_l (ZF.modelsKP Z))).finite_image_l Z hw sx sy ts th cl (fun n hn => κS n (nat n hn)) pq fin).2
  have eq : Q = P := Z.1.eq_of_same_members Q P fun y => (image y).trans
    ⟨fun ⟨x, hx, xy⟩ => (map.inject.1.1.2 x y x xy (fixed x (low x hx))).symm ▸ hx,
      fun hy => ⟨y, hy, fixed y (low y hy)⟩⟩
  exact eq ▸ pq

private theoremₛ js_cover_terminal_name_unique_l {S H B C c V d R j}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    {a p x : {z // M.mem z S}} {b q y : {z // M.mem z H}}
    (ab : Rd_entry_d a.val b.val j) (pq : Rd_entry_d p.val q.val j)
    (xy : Rd_entry_d x.val y.val j) :
    (∀ z : {z // M.mem z S}, Formula.satisfies
      (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) z a p)
      pr_sp_name_m → z = x) ↔
    (∀ z : {z // M.mem z H}, Formula.satisfies
      (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1) z b q)
      pr_sp_name_m → z = y) := by
  let X := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1
  let Y := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1
  let prior {N : Structure.{u}} (s p x : N.Domain) : Env N 3 :=
    ⟨Fin.cases s (Fin.cases p (fun _ => x)), fun _ => p⟩
  let slot : Fin 3 → Fin 4 := Fin.castSucc
  let value := pr_sp_name_m.rename slot
  have cv : value.FreeClosed := (Definitional.Formula.freeClosed_rename ..).mpr pr_sp_name_closed_l
  have sv : Pr_sigma1_d value := pr_sp_name_sigma1_l.bind_l (fun i => .bound (slot i))
  let sameValue : Formula 1 4 := Formula.extensionalEq .newest (.bound 3)
  let unequal := pr_base_m (.neg sameValue)
  have ce : sameValue.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩
  have de : sameValue.IsDelta0 := .atom ..
  have du : Pr_delta_d unequal := .pure (.neg de)
  have cu : unequal.FreeClosed := pr_base_closed_l _ ce
  obtain ⟨bad, sb, cb, read⟩ := pr_s1_guard_l du cu sv cv
  have core {N : Structure.{u}} (s p x z : N.Domain) :
      Formula.satisfies ((prior (N := N) s p x).push z) value ↔
        Formula.satisfies (js_cover_name_env_l (N := N) z s p) pr_sp_name_m := by
    let η := (prior (N := N) s p x).push z
    exact (Formula.satisfies_rename η slot pr_sp_name_m).trans
      (Formula.closed_env_l pr_sp_name_m pr_sp_name_closed_l
        (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
  have deny {T E g G : M.Domain} (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) g T E G) (tr : M.TransitiveSet T)
      (s p x : {z // M.mem z T}) :
      ¬ Formula.satisfies (prior (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := G) hs.1.2.1) s p x) (.existsE bad) ↔
        ∀ z : {z // M.mem z T}, Formula.satisfies
          (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := G) hs.1.2.1) z s p) pr_sp_name_m → z = x := by
    let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := G) hs.1.2.1
    have badRead (z : N.Domain) :
        Formula.satisfies ((prior (N := N) s p x).push z) bad ↔
          z ≠ x ∧ Formula.satisfies (js_cover_name_env_l (N := N) z s p) pr_sp_name_m := by
      let η := (prior (N := N) s p x).push z
      let ξ := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) η
      have equality : Formula.satisfies ξ sameValue ↔ z.val = x.val :=
        Formula.satisfies_extensionalEq_iff_eq Z.1 ξ .newest (.bound 3)
      have neq : Formula.satisfies η unequal ↔ z ≠ x :=
        (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tr η (.neg sameValue) (.neg de)).trans
          ((Formula.satisfies_neg_iff ξ sameValue).trans
            (not_congr (equality.trans ⟨Subtype.ext, congrArg Subtype.val⟩)))
      exact (read (N := N) η).trans (and_congr neq (core (N := N) s p x z))
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun h z hz => Classical.byContradiction (fun ne => h ⟨z, (badRead z).mpr ⟨ne, hz⟩⟩),
      fun h ⟨z, hz⟩ => let no := (badRead z).mp hz; no.1 (h z no.2)⟩
  have opposite := not_congr (map.source (.existsE bad) cb (.existsE sb)
    (prior (N := X) a p x) (prior (N := Y) b q y) (Fin.cases ab (Fin.cases pq (fun _ => xy))))
  exact (deny sx ts a p x).symm.trans (opposite.trans (deny sy th b q y))

/-- 搬运单个值与存在性，并反射相对于原命名值的单值性。 -/
theoremₛ js_cover_terminal_first_name_map_l {S H B C c V d R j}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (ts : M.TransitiveSet S) (th : M.TransitiveSet H)
    {a p : {z // M.mem z S}} {b q : {z // M.mem z H}}
    (ab : Rd_entry_d a.val b.val j) (pq : Rd_entry_d p.val q.val j) :
    let src (x : {z // M.mem z S}) := Formula.satisfies
      (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) x a p) pr_sp_name_m
    let dst (y : {z // M.mem z H}) := Formula.satisfies
      (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1) y b q) pr_sp_name_m
    (∀ (x : {z // M.mem z S}) (y : {z // M.mem z H}), Rd_entry_d x.val y.val j → (src x ↔ dst y)) ∧
      ((∃ x, src x) ↔ ∃ y, dst y) ∧
      ∀ (x : {z // M.mem z S}) (y : {z // M.mem z H}), Rd_entry_d x.val y.val j →
        ((∀ z, src z → z = x) ↔ ∀ z, dst z → z = y) := by
  let X := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1
  let Y := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1
  let ρ : Env X 2 := ⟨Fin.cases a (fun _ => p), fun _ => p⟩
  let η : Env Y 2 := ⟨Fin.cases b (fun _ => q), fun _ => q⟩
  have existence := map.source (.existsE pr_sp_name_m) pr_sp_name_closed_l (.existsE pr_sp_name_sigma1_l)
    ρ η (Fin.cases ab (fun _ => pq))
  refine ⟨?_, ?_, ?_⟩
  · intro x y xy
    exact map.source pr_sp_name_m pr_sp_name_closed_l pr_sp_name_sigma1_l
      (js_cover_name_env_l (N := X) x a p) (js_cover_name_env_l (N := Y) y b q)
      (Fin.cases xy (Fin.cases ab (fun _ => pq)))
  · exact (js_cover_name_exists_l (N := X) a p pr_sp_name_m).symm.trans
      (existence.trans (js_cover_name_exists_l (N := Y) b q pr_sp_name_m))
  · intro x y xy
    exact js_cover_terminal_name_unique_l Z sx sy map ts th ab pq xy

/-- 第一约化的真实生成壳在比较终点上得到原有限名字的唯一值。
    所用标准参数、有限集、原值和目标值都由同一条比较图连接。 -/
theoremₛ js_cover_terminal_first_hull_names_l
    {ω κ S H B C c V d R j A α ρ p p' β U Q e L G γ O}
    (hw : M.IsOmega ω) (nat : M.MemberSubset ω κ)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1) (th : M.TransitiveSet H)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (same : ∀ y, M.mem y S → (M.mem y A ↔ M.mem y B))
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c S ρ) (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c S ρ p β U Q e L)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ S O)
    (seed : ∀ y, M.mem y G ↔ M.mem y ρ ∨ y = p)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A S O G S) (low : M.MemberSubset ρ κ)
    (parameter : Rd_entry_d p p' j) :
    ∀ x u, Rd_entry_d x u j → ∃ P, ∃ ph : M.mem P H, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P κ ∧
      ∀ y : {z // M.mem z H}, Formula.satisfies
        (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1)
          y ⟨P, ph⟩ ⟨p', map.inject.1.output_mem_of_pairMember parameter⟩) pr_sp_name_m ↔ y.val = u := by
  intro x u xu
  let Ki := ZF.models_kpi_l Z
  have ts := ja_value_trans_l Ki level
  have cl := (ja_value_closed_l Ki oa level).1
  obtain_dep ⟨P, _, fin, bound, named⟩ :=
    reduct.hull_name_l Z hw oa level sx same projectum og ord seed hull (map.inject.1.input_mem_of_pairMember xu)
  have lowP : M.MemberSubset P κ := fun y hy => low y (bound y hy)
  have pp := js_cover_terminal_fixed_support_l Z hw nat sx sy map ts th cl fixed fin lowP
  let a : {z // M.mem z S} := ⟨P, map.inject.1.input_mem_of_pairMember pp⟩
  let b : {z // M.mem z H} := ⟨P, map.inject.1.output_mem_of_pairMember pp⟩
  let s : {z // M.mem z S} := ⟨p, map.inject.1.input_mem_of_pairMember parameter⟩
  let t : {z // M.mem z H} := ⟨p', map.inject.1.output_mem_of_pairMember parameter⟩
  let v : {z // M.mem z S} := ⟨x, map.inject.1.input_mem_of_pairMember xu⟩
  let w : {z // M.mem z H} := ⟨u, map.inject.1.output_mem_of_pairMember xu⟩
  have mapped := js_cover_terminal_first_name_map_l Z sx sy map ts th
    (a := a) (b := b) (p := s) (q := t) pp parameter
  have src z : Formula.satisfies (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) z a s)
      pr_sp_name_m ↔ z.val = x := named _ rfl rfl
  have unique := (mapped.2.2 v w xu).mp (fun z h => Subtype.ext ((src z).mp h))
  have value := (mapped.1 v w xu).mp ((src v).mpr rfl)
  exact ⟨P, b.property, fin, lowP, fun y =>
    ⟨fun h => congrArg Subtype.val (unique y h), fun h => (Subtype.ext h : y = w).symm ▸ value⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

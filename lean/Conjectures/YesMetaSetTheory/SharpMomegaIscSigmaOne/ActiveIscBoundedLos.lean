import Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas.ActiveIscBoundedFormula
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

/-! # 原 ISC 短超幂在有限支撑代表上的主动 Łoś 定理

窗口及四个主动语义参数在所选支撑上使用原常值图的代表。对实参只要求原商中的
实际代表关系。窗口属籍与编译后的主动语句一起进入同一次有界 Łoś。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private def momega_isc_inside_m {d : Nat} (U : Term d) :
    {n : Nat} → (Fin n → Term d) → Formula 1 d
  | 0, _ => .imp (.mem U U) (.mem U U)
  | _ + 1, args => .conj (.mem (args 0) U) (momega_isc_inside_m U (fun i => args i.succ))

private theoremₛ momega_isc_inside_delta_l {d} (U : Term d) :
    ∀ {n} (args : Fin n → Term d), (momega_isc_inside_m U args).IsDelta0 := by
  intro n
  induction n with
  | zero => intro _; exact .imp (.mem ..) (.mem ..)
  | succ n ih => intro args; exact .conj (.mem ..) (ih (fun i => args i.succ))

private theoremₛ momega_isc_inside_closed_l {d} (U : Term d) (hU : U.freeSupport = []) :
    ∀ {n} (args : Fin n → Term d), (∀ i, (args i).freeSupport = []) →
      (momega_isc_inside_m U args).FreeClosed := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨⟨hU, hU⟩, hU, hU⟩
  | succ n ih =>
    intro args closed
    exact ⟨⟨closed 0, hU⟩, ih (fun i => args i.succ) (fun i => closed i.succ)⟩

private theoremₛ momega_isc_inside_sat_l {d} (U : Term d) (ρ : Env M d) :
    ∀ {n} (args : Fin n → Term d), Formula.satisfies ρ (momega_isc_inside_m U args) ↔
      ∀ i, M.mem ((args i).eval ρ) (U.eval ρ) := by
  intro n
  induction n with
  | zero =>
    intro args
    rw [momega_isc_inside_m, Formula.satisfies_imp_iff]
    exact ⟨fun _ i => Fin.elim0 i, fun _ h => h⟩
  | succ n ih =>
    intro args
    rw [momega_isc_inside_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, ih]
    exact ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun i => h i.succ⟩⟩

private theoremₛ momega_isc_los_compile_l (hZF : M.Models ZF) {U ω κ ξ G X : M.Domain}
    (tr : M.TransitiveSet U) (tx : M.TransitiveSet X) (uX : M.mem U X) (gU : M.mem G U)
    {n d} (p : MomegaIscBounded n) (ρ : Env M d) (args : Fin n → Term d)
    (u w k b f : Term d) (hu : u.eval ρ = U) (hw : w.eval ρ = ω) (hk : k.eval ρ = κ)
    (hb : b.eval ρ = ξ) (hf : f.eval ρ = G) (inside : ∀ j, M.mem ((args j).eval ρ) U) :
    Formula.satisfies ρ (p.compile args u w k b f) ↔
      p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP hZF) ω κ ξ X G D g ζ)
        (Definitional.Env.substitute ρ args) := by
  refine p.compile_sat_l hZF.1 tr (fun D g ζ _ gU' _ => ?_) ρ args u w k b f hu hw hk hb hf inside
  constructor
  · rintro ⟨ζξ, atom⟩
    exact (momega_isc_bounded_atom_iff_l hZF tr gU gU' (tx U uX g gU') ζξ).mp atom
  · intro atom
    exact ⟨atom.1, (momega_isc_bounded_atom_iff_l hZF tr gU gU' (tx U uX g gU') atom.1).mpr atom⟩

/-- 原短商中任意同支撑元组的主动有界真值，在原测度行的一个源内测试集上读回。 -/
theoremₛ momega_isc_bounded_los_l
    {ω κ κ' K L ξ ξ' X R G G' J O H A v T V q b c C W d N S t e i n D a Q U U' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R) (family : Em_source_d ω κ L X G)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X G)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X R G J O H A v T V) (limit : Di_limit_d A v T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C W) (tn : M.TransitiveSet N) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d N S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b X R) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b d X N i)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d C N e) (constants : Ep_constants_d X q t) (comp : It_comp_d t e i)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
    (row : Rd_entry_d a Q G) (tr : M.TransitiveSet U) (gU : M.mem G U)
    (uImage : Rd_entry_d U U' i) (wImage : Rd_entry_d ω ω i) (kImage : Rd_entry_d κ κ' i)
    (bImage : Rd_entry_d ξ ξ' i) (gImage : Rd_entry_d G G' i)
    {m} (p : MomegaIscBounded m) (ρ : Env M m) (f : Fin m → M.Domain)
    (values : ∀ j, Ep_value_d q e a (f j) (ρ.bound j)) :
    ((∀ j, M.mem (ρ.bound j) U') ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ' ξ' N G' B g ζ) ρ) ↔
      ∃ B, M.mem B X ∧ M.mem B Q ∧ M.MemberSubset B D ∧
        ∀ s, M.mem s B → ∀ τ : Env M m, (∀ j, Rd_entry_d s (τ.bound j) (f j)) →
          (∀ j, M.mem (τ.bound j) U) ∧
            p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ ξ X G B g ζ) τ := by
  have tx := source.transitive
  have uX := map.1.1.input_mem_of_pairMember uImage
  have uN := map.1.1.output_mem_of_pairMember uImage
  have gU' := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega mx target gImage uImage).mp gU
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega tx tn mx target map (n := 1) (Formula.isTransitive .newest)
    (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _)
    ⟨fun _ => U, fun _ => U⟩ ⟨fun _ => U', fun _ => U'⟩ (fun _ => uImage)
  simp only [Formula.satisfies_isTransitive_iff] at move
  have tr' : M.TransitiveSet U' := move.mp tr
  have constant {x y} (edge : Rd_entry_d x y i) :=
    ep_value_constant_l (ZFC.models_zf_l ZC) source family system limit constants comp hn haJ ha space
      (map.1.1.input_mem_of_pairMember edge) edge
  obtain_dep ⟨aU, _, fU, cU, vU⟩ := constant uImage
  obtain_dep ⟨aW, _, fW, cW, vW⟩ := constant wImage
  obtain_dep ⟨aK, _, fK, cK, vK⟩ := constant kImage
  obtain_dep ⟨aB, _, fB, cB, vB⟩ := constant bImage
  obtain_dep ⟨aG, _, fG, cG, vG⟩ := constant gImage
  let args (j : Fin m) : Term (m + 5) := .bound j.succ.succ.succ.succ.succ
  let reps : Fin (m + 5) → M.Domain := Fin.cases aU (Fin.cases aW (Fin.cases aK (Fin.cases aB (Fin.cases aG f))))
  let η : Env M (m + 5) :=
    ⟨Fin.cases U' (Fin.cases ω (Fin.cases κ' (Fin.cases ξ' (Fin.cases G' ρ.bound)))), ρ.free⟩
  let ψ := p.compile args .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let φ : Formula 1 (m + 5) := .conj (momega_isc_inside_m .newest args) ψ
  have closed : φ.FreeClosed := ⟨momega_isc_inside_closed_l _ rfl args (fun _ => rfl),
    p.compile_closed_l _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl⟩
  have delta : φ.IsDelta0 := .conj (momega_isc_inside_delta_l _ args) (p.compile_delta_l ..)
  have represent : ∀ j, Ep_value_d q e a (reps j) (η.bound j) :=
    Fin.cases vU (Fin.cases vW (Fin.cases vK (Fin.cases vB (Fin.cases vG values))))
  have inTarget (h : ∀ j, M.mem (ρ.bound j) U') :
      Formula.satisfies η ψ ↔ p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ' ξ' N G' B g ζ) ρ :=
    momega_isc_los_compile_l (ZFC.models_zf_l ZC) tr' tn uN gU' p η args .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      rfl rfl rfl rfl rfl h
  have targetTruth : Formula.satisfies η φ ↔ (∀ j, M.mem (ρ.bound j) U') ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ' ξ' N G' B g ζ) ρ := by
    refine (Formula.satisfies_conj_iff ..).trans ?_
    have window : Formula.satisfies η (momega_isc_inside_m .newest args) ↔
        ∀ j, M.mem (ρ.bound j) U' := momega_isc_inside_sat_l .newest η args
    exact ⟨fun ⟨h, truth⟩ => ⟨window.mp h, (inTarget (window.mp h)).mp truth⟩,
      fun ⟨h, truth⟩ => ⟨window.mpr h, (inTarget h).mpr truth⟩⟩
  have los := ep_delta_value_l ZC source family coherent system limit model tn target collapse
    haJ ha space row φ closed delta reps η represent
  refine targetTruth.symm.trans (los.trans (exists_congr fun B => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun sub => ?_))
  constructor
  · intro holds s hs τ reads
    let θ : Env M (m + 5) :=
      ⟨Fin.cases U (Fin.cases ω (Fin.cases κ (Fin.cases ξ (Fin.cases G τ.bound)))), τ.free⟩
    have hD := sub s hs
    have point : ∀ j, Rd_entry_d s (θ.bound j) (reps j) :=
      Fin.cases (cU s hD) (Fin.cases (cW s hD) (Fin.cases (cK s hD)
        (Fin.cases (cB s hD) (Fin.cases (cG s hD) reads))))
    obtain ⟨h, truth⟩ := (Formula.satisfies_conj_iff ..).mp (holds s hs θ point)
    have inside : ∀ j, M.mem (τ.bound j) U := (momega_isc_inside_sat_l .newest θ args).mp h
    exact ⟨inside, (momega_isc_los_compile_l (ZFC.models_zf_l ZC) tr tx uX gU p θ args
      .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) rfl rfl rfl rfl rfl inside).mp truth⟩
  · intro holds s hs θ reads
    have hD := sub s hs
    have atU : (Term.newest : Term (m + 5)).eval θ = U :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fU).1.2 s (θ.bound 0) U (reads 0) (cU s hD)
    have atW : (Term.bound (1 : Fin (m + 5))).eval θ = ω :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fW).1.2 s (θ.bound 1) ω (reads 1) (cW s hD)
    have atK : (Term.bound (2 : Fin (m + 5))).eval θ = κ :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fK).1.2 s (θ.bound 2) κ (reads 2) (cK s hD)
    have atB : (Term.bound (3 : Fin (m + 5))).eval θ = ξ :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fB).1.2 s (θ.bound 3) ξ (reads 3) (cB s hD)
    have atG : (Term.bound (4 : Fin (m + 5))).eval θ = G :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) fG).1.2 s (θ.bound 4) G (reads 4) (cG s hD)
    let τ := Definitional.Env.substitute θ args
    obtain ⟨inside, truth⟩ := holds s hs τ (fun j => reads j.succ.succ.succ.succ.succ)
    apply (Formula.satisfies_conj_iff ..).mpr
    refine ⟨(momega_isc_inside_sat_l .newest θ args).mpr (fun j => atU.symm ▸ inside j), ?_⟩
    exact (momega_isc_los_compile_l (ZFC.models_zf_l ZC) tr tx uX gU p θ args .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      atU atW atK atB atG inside).mpr truth

end YesMetaZFC.SetTheory.InnerModel


import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeOrbit
import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch

/-! # 原参数码与同一长项商的轨道真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative
universe u
variable {M : Structure.{u}} {Z : M.Models ZF}

/-- 原程序的序数段和命名参数段在两个实际集合结构中各自拼接。
    每一段只要逐坐标由同一关系配对，补全后的全部内部原码即可搬运。 -/
private theoremₛ seed_orbit_mc_transfer_l
    {ω c X R d U P B B' b b' n m p p' s s' a len F root : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U P)
    (trX : M.TransitiveSet X) (trU : M.TransitiveSet U)
    {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} {nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U)} {rel : M.Domain → M.Domain → Prop}
    (elem : ∀ {k : Nat} (φ : Formula 1 k), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l X nx) k) (τ : Env (rt_model_l U nu) k),
        (∀ i, rel (ρ.bound i).val (τ.bound i).val) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (hn : M.mem n ω) (hm : M.mem m ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hs' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n U)
    (hp : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) p m B) (hp' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) p' m B')
    (within : M.MemberSubset B X) (within' : M.MemberSubset B' U)
    (hb : M.mem b X) (hb' : M.mem b' U) (defaults : rel b b')
    (first : ∀ i x y, Rd_entry_d i x s → Rd_entry_d i y s' → rel x y)
    (last : ∀ i x y, Rd_entry_d i x p → Rd_entry_d i y p' → rel x y)
    (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F root) :
    Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B b n a p s ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω d U B' b' n a p' s' := by
  have mo := hw.members_areOrdinals (ZF.modelsKP Z) m hm
  obtain ⟨k, q, hk, add, qf, head, tail⟩ :=
    ZF.fseq_join_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hm hs (hp.mono_target_l (kp_pair_l (ZF.modelsKP Z)) within)
  obtain ⟨k', q', _, add', qf', head', tail'⟩ :=
    ZF.fseq_join_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hm hs' (hp'.mono_target_l (kp_pair_l (ZF.modelsKP Z)) within')
  obtain ⟨_, _, uniqueness⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) n mo
  have same : k' = k := (uniqueness k' add').trans (uniqueness k add).symm
  subst k'
  have joined i x y (ix : Rd_entry_d i x q) (iy : Rd_entry_d i y q') : rel x y := by
    rcases (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) mo add).mp (qf.input_mem_of_pairMember ix) with h | ⟨j, hj, ij⟩
    · exact first i x y ((head.2 i x).mpr ⟨h, ix⟩) ((head'.2 i y).mpr ⟨h, iy⟩)
    · exact last j x y ((tail.2 j x).mpr ⟨hj, i, ij, ix⟩) ((tail'.2 j y).mpr ⟨hj, i, ij, iy⟩)
  obtain ⟨f, fill, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) qf hb
  obtain ⟨f', fill', _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) qf' hb'
  obtain ⟨_, nk⟩ := standard k hk
  obtain ⟨_, nr⟩ := standard root (hw.transitive (ZF.modelsKP Z) len form.2.1.1 root form.2.2)
  exact (mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm hp hk add qf head tail fill).trans
    ((ssat_fill_elementary_l Z source target trX trU (nc := nx) (nx := nu) (V := rel)
      elem form nr nk qf qf' fill fill' hb hb' defaults joined).trans
      (mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm hp' hk add qf' head' tail' fill').symm)

private theoremₛ seed_orbit_finite_truth_l {ω B T Δ S α c X R : M.Domain}
    (stage : SharpSeedCodeStage_m Z ω B T Δ S α) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (F : Bl_finite_eval_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)
      (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1)
      ((fun X : M.Domain => {x // M.mem x X}) α → (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1).Domain))
    {p} {terms : List ((fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T)} (valid : F.valid terms p)
    {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} {k : Nat} (φ : Formula 1 k) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l X nx) k) (τ : Env (rt_model_l stage.U stage.nonempty) k)
    (related : ∀ i, ∃ t ∈ terms,
      (F.value p t).val = (ρ.bound i).val ∧ (stage.collapse (stage.quotient.term t)).val = (τ.bound i).val) :
    Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
  obtain ⟨ts, slots⟩ := wt_collect_l related
  have placed : F.valid (List.ofFn ts) p := F.restrict (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (slots i).1) valid
  let Q := stage.quotient
  let A := rt_model_l X nx
  let U := rt_model_l stage.U stage.nonempty
  let σ : Env Q.model k := ⟨Q.term ∘ ts, fun _ => Q.term F.base⟩
  let η : Env A k := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let η₀ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) k := ⟨η.bound, η.free⟩
  have left : η.bound = ρ.bound := funext fun i => Subtype.ext (slots i).2.1
  have right : (image_env_l (M := Q.model) (N := U) stage.collapse σ).bound = τ.bound :=
    funext fun i => Subtype.ext (slots i).2.2
  exact (Formula.closed_env_l φ closed (ρ := η) (η := ρ) left).symm.trans
    ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx φ η).trans ((source_core_sat_l φ η₀).symm.trans
      ((Q.truth_l F (source_core_l φ) (source_core_closed_l φ closed) ts placed).symm.trans
        ((source_core_sat_l φ σ).trans
          ((formula_image_l stage.collapse stage.onto stage.member φ σ).trans
            (Formula.closed_env_l φ closed (ρ := image_env_l stage.collapse σ) (η := τ) right))))))

/-- 原程序用 B 补齐未赋值坐标。零元弱 Skolem 项给出同一个默认值，
    且任何后继重编号都固定这个项。 -/
theoremₛ sharp_seed_default_term_l {ω B α T c X R C E D L : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C E T D L)
    (BX : M.MemberSubset B X) :
    ∃ t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T, ∀ p, (bl_value_l Z source weak BX hw p t).val = B := by
  obtain ⟨⟨n, φ, fc, label, code⟩, arity, same⟩ :=
    st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak (.falsum : Formula 0 1) True.intro
  change n = 0 at arity
  subst n
  change HEq φ (.falsum : Formula 0 1) at same
  cases same
  let l : St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T := ⟨0, .falsum, fc, label, code⟩
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
  let v : Fin 0 → N.Domain := Fin.elim0
  let b : N.Domain := ⟨B, weak.point⟩
  let t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := .app l 0 Fin.elim0
  have native : St_value_d l.formula (fun _ => b) (St_pad_m b v) b b :=
    Or.inr ⟨fun ⟨_, yes⟩ => yes.1, rfl⟩
  obtain ⟨s, q, seq, pair, value⟩ :=
    (l.apply_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 b weak v (fun _ => b) b).mp native
  refine ⟨t, fun p => ?_⟩
  have eval : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) L (Subtype.val ∘ bl_seed_value_l Z source BX p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) B :=
    ⟨fun j => (v j).val, s, q, fun j => Fin.elim0 j, seq, pair, value⟩
  exact wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _ (bl_value_spec_l Z source weak BX hw p t) eval

/-- 沿同一原商的指定 ω 轨道，按原任务的全部内部公式码逐位读回。
    目标参数列及默认点都取自原坍塌，量词仍在实际目标集合结构内取值。 -/
theoremₛ SharpSeedCodeStage_m.orbit_truth_l
    {ω α κ B T Δ S c X R C E D L H θ e J Cf Qf S₀ Pf Tf A Ff : M.Domain}
    (stage : SharpSeedCodeStage_m Z ω B T Δ S α)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C E T D L)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (ord : M.IsOrdinal κ)
    (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ Pf Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e θ)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
    (start : (fun X : M.Domain => {x // M.mem x X}) α) {O : M.Domain} (orbit : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) O ω stage.U)
    (rows : ∀ n i, Num_d n i → Rd_entry_d i (stage.orbitPoint_m start n).val O)
    {m : Nat} (names : Fin m → (fun X : M.Domain => {x // M.mem x X}) B) {p : M.Domain}
    (params : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun i => (names i).val) p) :
    ∃ d P p' b', Smem_d (kp_pair_l (ZF.modelsKP Z)) d stage.U P ∧ M.mem b' stage.U ∧
      Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun i => (stage.termInClass_m (.gen (.inl (names i)))).val) p' ∧
      ∀ n a len F root s', M.mem n ω → Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F root →
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s' O n →
        ∃ s, Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧
          (Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B n a p s ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω d stage.U stage.U b' n a p' s') := by
  obtain ⟨base, readsBase⟩ := sharp_seed_default_term_l (α := α) hw src weak BX
  let Eval := bl_finite_source_l Z src tr weak BX HX hw stage.indexOrdinal ord κX cap
    ind family bp cover en inc witness base
  let val (t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T) := stage.collapse (stage.quotient.term t)
  let named (i : Fin m) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := .gen (.inl (names i))
  let b' := val base
  obtain ⟨p', params'⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) (fun i => (val (named i)).val)
  obtain ⟨Mlen, mlen⟩ := num_exists_l (ZF.modelsKP Z) m
  have mω := num_mem_l Z.1 hw mlen
  have pf := params.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) mlen (fun i => (names i).property)
  have pf' := params'.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) mlen (fun i => (val (named i)).property)
  obtain ⟨d, P, mdl, read⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := stage.U) ⟨b'.val, b'.property⟩
  let target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d stage.U P := ⟨mdl, read⟩
  let nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X) := ⟨⟨B, weak.point⟩⟩
  refine ⟨d, P, p', b'.val, target, b'.property, params', ?_⟩
  intro n a len F root s' hn form restriction
  obtain ⟨k, nk⟩ := standard n hn
  have sf' := restriction.isSetFunctionFromTo orbit (hw.transitive (ZF.modelsKP Z) n hn)
  let index (i : Fin k) := stage.orbitIndex_m start i.val
  let gen (i : Fin k) : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := .gen (.inr (index i))
  let terms := base :: (List.ofFn gen ++ List.ofFn named)
  have baseSlot : base ∈ terms := List.mem_cons.mpr (Or.inl rfl)
  have genSlot (i : Fin k) : gen i ∈ terms := List.mem_cons.mpr (Or.inr
    (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have nameSlot (i : Fin m) : named i ∈ terms := List.mem_cons.mpr (Or.inr
    (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  obtain ⟨place, valid⟩ := Eval.place terms
  have placed : Bl_finite_place_d Z Subtype.val H terms place := valid
  have support (i : Fin k) : index i ∈ bl_support_l Z terms :=
    (bl_support_iff_l Z).mpr ⟨gen i, genSlot i, by simp [gen, Wt_term_m.ord_support]⟩
  have grows {i j : Nat} (before : i < j) :
      M.mem (stage.orbitIndex_m start i).val (stage.orbitIndex_m start j).val := by
    induction j with
    | zero => exact (Nat.not_lt_zero _ before).elim
    | succ j ih =>
      have hj := stage.nextSpec (stage.orbitIndex_m start j)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ before) with eq | lt
      · exact eq.symm ▸ hj.predecessor_mem
      · exact (stage.indexOrdinal.mem (stage.orbitIndex_m start (j + 1)).property).transitive
          _ hj.predecessor_mem _ (ih lt)
  let xs (i : Fin k) := (place (index i)).val
  have xsH (i : Fin k) : M.mem (xs i) H := placed.1 _ (support i)
  obtain ⟨n', s, nn, seq, _, increasing⟩ := wt_increasing_sequence_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw ord xs
    (fun i => cap _ (xsH i)) (fun i j ij => placed.2 _ _ (support i) (support j) (grows ij))
  have eq : n' = n := num_unique_l Z.1 nn nk
  subst n'
  let rel (x y : M.Domain) := ∃ t ∈ terms, (Eval.value place t).val = x ∧ (val t).val = y
  have elem {k : Nat} (φ : Formula 1 k) (closed : φ.FreeClosed)
      (ρ : Env (rt_model_l X nx) k) (τ : Env (rt_model_l stage.U stage.nonempty) k)
      (pairs : ∀ i, rel (ρ.bound i).val (τ.bound i).val) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ :=
    seed_orbit_finite_truth_l stage src Eval valid φ closed ρ τ pairs
  have first i x y (ix : Rd_entry_d i x s) (iy : Rd_entry_d i y s') : rel x y := by
    obtain ⟨j, nj, xEq⟩ := (seq.entries i x).mp ix
    have edge := ((restriction.2 i (val (gen j)).val).mpr
      ⟨num_lt_l Z.1 nj nk j.isLt, rows j.val i nj⟩)
    have yEq := sf'.1.2 i (val (gen j)).val y edge iy
    refine ⟨gen j, genSlot j, ?_, yEq⟩
    change (bl_value_l Z src weak BX hw place (.gen (.inr (index j)))).val = x
    rw [bl_value_gen_l Z src weak BX hw]
    exact xEq
  have last i x y (ix : Rd_entry_d i x p) (iy : Rd_entry_d i y p') : rel x y := by
    obtain ⟨j, nj, xEq⟩ := (params.entries i x).mp ix
    have edge := (params'.entries i (val (named j)).val).mpr ⟨j, nj, rfl⟩
    have sourceValue := bl_value_spec_l Z src weak BX hw place (named j)
    change (Eval.value place (named j)).val = (names j).val at sourceValue
    exact ⟨named j, nameSlot j, sourceValue.trans xEq, pf'.1.2 i (val (named j)).val y edge iy⟩
  have sf := seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nk xsH
  have defaults : rel B b'.val := ⟨base, baseSlot, readsBase place, rfl⟩
  exact ⟨s, fn0_of_function_l (ZF.modelsKP Z) sf, increasing,
    seed_orbit_mc_transfer_l (Z := Z) hw standard src target tr stage.layer.target_transitive
      (nx := nx) (nu := stage.nonempty) (rel := rel) elem hn mω
      (sf.mono_target_l (kp_pair_l (ZF.modelsKP Z)) HX) sf' pf pf' BX (fun _ h => h) weak.point b'.property defaults first last form⟩

end YesMetaZFC.SetTheory.InnerModel

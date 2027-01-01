import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameIsomorphism

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Claim 5.23 的存在见证沿实际名字商复制。解包源商的存在行，构造目标赋值，
    保留复制行与赋值配对，并推出目标商上的矩阵真值。 -/
theoremₛ js_early_skolem_actual_quotient_matrix_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W cC J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W' cC'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁
      ν Fₚ r₀ o i s : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (ambient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cC C W) (ambient' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cC' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (nonempty : ∃ H, Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s) :
    ∃ U U' B₀ B₁ V V' k,
      Ssub_d (kp_pair_l (ZF.modelsKP Z)) cC B₀ C W U V ∧ Ssub_d (kp_pair_l (ZF.modelsKP Z)) cC' B₁ C' W' U' V' ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U U' ∧
      (∀ H, M.mem H U ↔ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H) ∧
      (∀ H H', Rd_entry_d H H' k ↔ M.mem H U ∧
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H') ∧
      ∀ {E₀ E₁ f₀ g₀ : M.Domain},
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U' →
        M.mem f₀ E₀ → M.mem g₀ E₁ → Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω k f₀ g₀ →
        Ssat_d (kp_pair_l (ZF.modelsKP Z)) U V E₀ Fₚ ν r₀ f₀ →
        ∃ x f y g, M.mem x U ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i x f ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U V E₀ Fₚ ν s f ∧ M.mem y U' ∧ Rd_entry_d x y k ∧ M.mem g E₁ ∧
          Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω k f g ∧
          Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' V' E₁ Fₚ ν s g := by
  obtain_dep ⟨U, U', B₀, B₁, V, V', k, sub, sub', bij, _, named, rows⟩ :=
    js_early_skolem_named_iso_l Z source target mx my root crit owner owner' mn mn' map
      κfixed low agree agree' length fF family family' system limit system' limit'
      ambient ambient' oa hx ob hy og hl od hp sx sy skolem projectum lt uu nonempty
  have atoms a b x y (ax : Rd_entry_d a x k) (by' : Rd_entry_d b y k) :
      Rd_entry_d a b V ↔ Rd_entry_d x y V' := by
    obtain_dep ⟨ha, ax'⟩ := (rows a x).mp ax
    obtain_dep ⟨hb, by''⟩ := (rows b y).mp by'
    have xU' := bij.1.1.output_mem_of_pairMember ax
    have yU' := bij.1.1.output_mem_of_pairMember by'
    have eq := js_early_skolem_match_atoms_l Z source target mx my root crit owner owner' mn mn' map
      κfixed low agree agree' length fF family family' system limit system' limit'
      oa hx og hl sx projectum lt uu ax' by''
    have left := (sub.relation a b).trans ((and_iff_right ha).trans (and_iff_right hb))
    have right := (sub'.relation x y).trans ((and_iff_right xU').trans (and_iff_right yU'))
    exact left.trans (eq.2.trans right.symm)
  obtain_dep ⟨slotMem, bodyRef⟩ := (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have rMem := (program.2.1.2.2 r₀).mpr ⟨o, instruction⟩
  have bodyMem := program.2.1.1.transitive r₀ rMem s bodyRef
  refine ⟨U, U', B₀, B₁, V, V', k, sub, sub', bij, named, rows, ?_⟩
  intro E₀ E₁ f₀ g₀ hE hE' hf hg assign sourceRow
  obtain_dep ⟨_, eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z U V E₀ Fₚ program.2.1.1
  obtain_dep ⟨x, f, xU, sourceUpdate, sourceTruth⟩ :=
    (ssat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z program eval instruction existsOp hf).mp sourceRow
  obtain_dep ⟨y, yU', xy⟩ := bij.1.1.2.2 x xU
  obtain_dep ⟨g, targetUpdate, targetFn⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE' g₀).mp hg) slotMem yU'
  have fE : M.mem f E₀ := (hE f).mpr
    (sourceUpdate.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE f₀).mp hf) slotMem xU)
  have gE' : M.mem g E₁ := (hE' g).mpr targetFn
  have paired := assign.update_l (kp_pair_l (ZF.modelsKP Z)) bij.1.1.1 xy sourceUpdate targetUpdate
  have truth := smap_row_l (kp_pair_l (ZF.modelsKP Z)) Z bij atoms hE hE' program bodyMem f g fE gE' paired
  exact ⟨x, f, y, g, xU, sourceUpdate, sourceTruth, yU', xy, gE', targetUpdate, paired, truth.mp sourceTruth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

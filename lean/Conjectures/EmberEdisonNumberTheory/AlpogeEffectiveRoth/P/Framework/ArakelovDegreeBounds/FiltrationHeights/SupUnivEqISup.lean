module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Const
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Sums
variable {K : Type} [Field K] {M N P : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev subInProof_89 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (A i)

omit [Fintype ι] in
theorem monotoneISupLeLe (c : FiniteMassSubmoduleSystem.LaxHom M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => c.app Unit (A i)) ≤ FiniteMassSubmoduleSystem.rank (subInProof_89 t A) := by
  rw [← c.rank_app κ]
  exact FiniteMassSubmoduleSystem.strictMono_rank.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.app κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem submatrixIdentity_27 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : FiniteMassSubmoduleSystem.rank (subInProof_89 (t.submatrix r s) (A ∘ s)) = FiniteMassSubmoduleSystem.rank (subInProof_89 t A) := by
  classical
  have ker : SubmoduleSystem.Sub.comap (matrixInProof_76 K r) (⊥ : M.Sub κ') = ⊥ :=
    SubmoduleSystem.Sub.comapSubmoduleEqBot (s := matrixInProof_76 K r.symm) (by ext i j; simp [matrixEqSubmatrix, matrixInProof_76, Matrix.one_apply, eq_comm])
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (matrixInProof_76 K r) (subInProof_89 t A), ker, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  congr 1
  rw [subInProof_89, subInProof_89, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (SubmoduleSystem.Sub.map (matrixInProof_76 K r)) (SubmoduleSystem.Sub.subDirectSumSubmodules _) (SubmoduleSystem.Sub.subEqBot_2 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, SubmoduleSystem.Sub.scalarColumnImageIdentity_3]
  congr 1
  funext k
  simp [matrixInProof_76, Matrix.mulVec, dotProduct]

theorem appSub_5 (c : FiniteMassSubmoduleSystem.LaxHom M N) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.app Unit U) {A : M.Sub κ} (hA : SubmoduleSystem.GeneratedBy 𝒰 κ A) : φ.app κ A = c.app κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.app ι A → φ.app ι A = c.app ι A :=
    fun h => RealValuedLattice.aEqB_3 (L := N.Sub _) h ((c.rank_app _ _).trans (hφ _ _).symm).le
  have leTransZeroLeOne : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.app ι A ≤ φ.app ι A → φ.app ι A = c.app ι A :=
    fun h => (RealValuedLattice.aEqB_3 (L := N.Sub _) h ((hφ _ _).trans (c.rank_app _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.appEqBot]; exact bot_le)
  | inf _ _ x y => exact leTransZeroLeOne (by rw [φ.appIdentity, x, y]; exact (c.app _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.appIdentity_3, x, y]; exact (c.app _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.app_map, x]; exact c.map_le t _)
  | comap t _ x => exact leTransZeroLeOne (by rw [φ.app_comap, x]; exact c.le_comap t _)

theorem subIdentity_55 (c : FiniteMassSubmoduleSystem.LaxHom M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.genClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => c.app Unit (A i)) = FiniteMassSubmoduleSystem.rank (subInProof_89 t A)) :
    ∃ φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.app κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, logLeNatAbs⟩ := FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap M N U (fun x => c.app Unit (U x)) rfl (c.app_top Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← submatrixIdentity_27 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← submatrixIdentity_27 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (L := M.Sub κ) (L' := N.Sub κ) (s := {A | SubmoduleSystem.GeneratedBy 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FiniteMassSubmoduleSystem.appSub φ (logLeNatAbs κ) A B).le)
    (RealValuedLattice.subBound_4 (c.app κ).mono (c.rank_app κ)) fun A hA => appSub_5 c φ logLeNatAbs (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev MatrixSubCarrier (M : FiniteMassSubmoduleSystem.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def supUnivEqISup (d : FiniteMassSubmoduleSystem.LaxHom M N) (q : MatrixSubCarrier M) : ℝ := FiniteMassSubmoduleSystem.rank (subInProof_89 q.2.2.1 fun i => d.app Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → FiniteMassSubmoduleSystem.{0} K} {Ω : FiniteMassSubmoduleSystem.{0} K} (U : LieFinrankCondition 𝒰 N' Ω)
theorem LieFinrankCondition.clsIdentity_5 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => subInProof_89 t fun k => A k i) = subInProof_89 t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.idealInclusionIdentity_4 (0 : Matrix κ κ K) ⊥
    simp only [SubmoduleSystem.Sub.matrixEqBot] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => SubmoduleSystem.Sub.columnImage (fun l => t l k) (A k i))
    (U.cls κ) (U.idealInclusionIdentity κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.idealInclusionIdentity_4 _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem tendstoGt_37 (O : FamIsClosedIInterData K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → FamIsClosedIInterData K G)
    (d : ∀ i, ZModSubAppLeComapData O.a (O' i).a) : ∃ (Ω : FamIsClosedIInterData K G) (D : ZModSubAppLeComapData O.a Ω.a),
      (∀ x x', (∀ i, L2Filtration.IsOpposite ((d i).linearMapIff x) ((d i).linearMapIff x')) → L2Filtration.IsOpposite (D.linearMapIff x) (D.linearMapIff x')) ∧
      ∀ q, Tendsto (fun i => supUnivEqISup (d i).toLaxHom q) 𝒰 (𝓝 (supUnivEqISup D.toLaxHom q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := existsSubGtCls 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.subEqApp one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, grImpl, linearMapIff⟩ := U.clsIdentity_2 one Set.univ univ_mem fun i _ => (d i).toLaxHom
  have hClsIdentity : ∀ κ [Fintype κ] S, D.app κ S = U.cls κ fun i => (d i).app κ S := fun κ _ S => grImpl κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.eNNRealLeMetric one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' topInProof => ?_, fun q => ?_⟩
  · rw [hClsIdentity, hClsIdentity]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).zMod_5 g κ S⟩)
  · obtain ⟨matrixAddBoundGt, ex⟩ := linearMapIff x (fun i => (d i).linearMapIff x) fun _ _ => rfl
    obtain ⟨hEx_3, ex'⟩ := linearMapIff x' (fun i => (d i).linearMapIff x') fun _ _ => rfl
    have zero := U.limIdentity_2 one 0 matrixAddBoundGt
    simp only [RadialMetricAction.valueEqZero_3] at zero
    change D.mapFiltration x ⊞₂ D.mapFiltration x' = 0
    rw [ex, ex', ← U.limIdentity one matrixAddBoundGt hEx_3, ← zero]
    exact congrArg _ (funext topInProof)
  · have e : supUnivEqISup D q = ultralimit 𝒰 fun i => supUnivEqISup (d i).toLaxHom q := by
      simp only [supUnivEqISup, hClsIdentity]
      rw [← U.clsIdentity_5, U.idealInclusionIdentity_3]
    rw [e]
    refine tendstoTendstoGt 𝒰 (C := FiniteMassSubmoduleSystem.rank (subInProof_89 q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ supUnivEqISup (d i).toLaxHom q from ENNReal.toReal_nonneg)]
    exact monotoneISupLeLe _ _ _

theorem existsPreorderLift (O : FamIsClosedIInterData K G) {I : Type} [Nonempty I] (O' : I → FamIsClosedIInterData K G) (d : ∀ i, ZModSubAppLeComapData O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => supUnivEqISup (d i).toLaxHom) : ∃ (Ω : FamIsClosedIInterData K G) (D : ZModSubAppLeComapData O.a Ω.a),
      (∀ x x', (∀ i, L2Filtration.IsOpposite ((d i).linearMapIff x) ((d i).linearMapIff x')) → L2Filtration.IsOpposite (D.linearMapIff x) (D.linearMapIff x')) ∧
      ∀ i, supUnivEqISup D.toLaxHom ≤ supUnivEqISup (d i).toLaxHom := by
  let _ : Preorder I := .lift fun i => supUnivEqISup (d i).toLaxHom
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, topInProof, lim⟩ := tendstoGt_37 O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, topInProof, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem degreeEqZero {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem existsChainIsChain (O : FamIsClosedIInterData K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, L2Filtration.IsOpposite (x j) (x' j)) :
    ∃ (O₁ : FamIsClosedIInterData K G) (d : ZModSubAppLeComapData O.a O₁.a), (∀ j, L2Filtration.IsOpposite (d.linearMapIff (x j)) (d.linearMapIff (x' j))) ∧
      ∀ (O₂ : FamIsClosedIInterData K G) (c : ZModSubAppLeComapData O₁.a O₂.a), (∀ j, L2Filtration.IsOpposite (c.linearMapIff (d.linearMapIff (x j))) (c.linearMapIff (d.linearMapIff (x' j)))) →
        supUnivEqISup (d.trans c).toLaxHom = supUnivEqISup d.toLaxHom := by
  let s : Set (MatrixSubCarrier O.M → ℝ) := {r | ∃ (O₁ : FamIsClosedIInterData K G) (d : ZModSubAppLeComapData O.a O₁.a),
    (∀ j, L2Filtration.IsOpposite (d.linearMapIff (x j)) (d.linearMapIff (x' j))) ∧ supUnivEqISup d.toLaxHom = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, topInProof, le⟩ := existsPreorderLift O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => topInProof _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := degreeEqZero s ⟨_, O, (SubAppZModLeComapData.reflImpl O.a).valueNonnegPolynomialLe, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : supUnivEqISup (d.trans c).toLaxHom ≤ supUnivEqISup d.toLaxHom := fun q => monotoneISupLeLe c.toLaxHom _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end ArithmeticProofFramework.ResidueGeometry

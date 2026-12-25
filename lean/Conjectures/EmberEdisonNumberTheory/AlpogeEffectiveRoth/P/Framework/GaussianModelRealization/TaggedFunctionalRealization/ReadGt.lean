module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.IsGLBGtSub

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub PreorderSubMonotoneTagData
variable {C R : Type} {r r' : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem leSupMemUnivLe_4 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem lowBound (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem elimIdentity_51 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (leSupMemUnivLe_4 ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => leSupMemUnivLe_4 ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (leSupMemUnivLe_4 ρ a i)]

theorem lowIdentity_16 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (lowBound ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => lowBound ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (lowBound ρ b k)]

theorem lowIdentityTagGt (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem lowIdentity_4 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem lowBound_2 {u u₀ : C} (h : r.TagMatrixCondition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← relEqENNReal_7 ρ, ← relEqENNReal_7 ρ, elimIdentity_51, elimIdentity_51, lowIdentityTagGt, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← lowIdentityTagGt, relEqENNReal_7]; exact ENNReal.coe_ne_top
  rw [← ρ.M.relIdentity, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.relIdentity, ρ.M.relIdentity] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem tagIsGLBLe {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← relEqENNReal_7 ρ, ← relEqENNReal_7 ρ, lowIdentity_16, lowIdentity_16, lowIdentity_4, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← lowIdentity_4, relEqENNReal_7]; exact ENNReal.coe_ne_top
  rw [inf_comm, relIdentity_61, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem relDistinct_15 (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.relIdentity, relEqENNReal_3]; exact ENNReal.coe_ne_top

private theorem pderivEqAeval : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  isGLBGtSub ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (relDistinct_15 ρ k₀ _)

theorem isGLBEqMul : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aevalEqRange k₀ γ c b) := by
  have h := (pderivEqAeval ρ k₀ γ c b).imp fun _ => And.left
  rw [aevalEqRange, dite_eq_left h]
  exact h.choose_spec

theorem leRflZeroMulLe {y : ℝ} (hy : 0 ≤ y) : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLBEqMul ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem traceEqZero_2 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.aevalEqRange k₀ γ c b :=
  (isGLBEqMul ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem relBound_31 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, isOpenMemTarget⟩ := pderivEqAeval ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := isOpenMemTarget ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(isGLBEqMul ρ k₀ γ c b).unique hG]
    exact (ρ.M.relBound_3 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem univInProof_2 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.aevalEqRange k₀ γ c b ≤ ρ.aevalEqRange k₀ γ c' b' :=
  traceEqZero_2 ρ k₀ γ c' b' fun y hy => (leRflZeroMulLe ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monotoneInProof_7 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem relEqENNReal_43 (h : r.LocSubmoduleCondition_2) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.ackMembership k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.monotoneInProof_7 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.relIdentity, ρ.M.relIdentity, relEqENNReal_3, relEqENNReal_3] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.ackMembership k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, PreorderMatrixColTagData.ackMembership,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem isGLBIdentity (h : r.LocSubmoduleCondition_2) : IsGLB {A | ∃ b' < b, A = ρ.aevalEqRange k₀ γ c b'} (ρ.aevalEqRange k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ univInProof_2 ρ k₀ γ le_rfl hb.le, fun G hG => traceEqZero_2 ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.ackMembership k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.ackMembership k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← relEqENNReal_43 ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.relBound_3 ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((leRflZeroMulLe ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : PreorderSubMonotoneTagData r')

theorem basicEmptyGt_2 (x : Tag C) :
    SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [matrixEqUniv, topIdentity_7, nIdentity, lowIdentity_4] using h

theorem infGt_2 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using basicEmptyGt_2 ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (basicEmptyGt_2 ρ k₀ ρ' (x y)).inf ih

private theorem tendstoGtRel_12 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε n)
    (algebraMapInProof_154 : ∀ n, Y n ⊆ Z n) (hZImpl : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) +
      ρ.M.rel (ρ.aevalEqRange k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => leRflZeroMulLe ρ k₀ γ c b (hZImpl n y hy)), add_zero]
  exact (ρ.M.relBound_3 (inf_mono (algebraMapInProof_154 n)) _).trans (hY n)

theorem readGt : SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aevalEqRange k₀ γ c b) (ρ'.aevalEqRange k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY isOpenMemTarget using fun n => relBound_31 ρ k₀ γ c b (pos n)
  choose Y' hY' valuationIff_2 using fun n => relBound_31 ρ' k₀ γ c b (pos n)
  have hZImpl : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => infGt_2 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendstoGtRel_12 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero isOpenMemTarget
      (fun _ => subset_union_left.trans (subset_insert _ _)) hZImpl)
    (tendstoGtRel_12 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero valuationIff_2
      (fun _ => subset_union_right.trans (subset_insert _ _)) hZImpl)
end cut

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory

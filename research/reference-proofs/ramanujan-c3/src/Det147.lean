import Block147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

abbrev mixed := Subgroup.closure (rotations C)

theorem mixed_det (P : Square m) (hp : P * P = P)
    (hc : ∀ x ∈ mixed C, P * x.val = x.val * P) :
    ∀ x ∈ mixed C, ‖(block P x.val).det‖ = 1 := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | one => exact block_one P
  | mul x y hx hy ix iy =>
    rw [Units.val_mul,det_block_mul _ _ _ hp (hc x hx),ix,iy,mul_one]
  | inv x hx ih =>
    have h := det_block_mul _ _ ((x⁻¹).val) hp (hc x hx)
    rw [Units.mul_inv,block_one,ih,one_mul] at h
    exact h.symm
  | mem x hx =>
    have h := Subgroup.subset_closure hx
    have hi := (mixed C).inv_mem h
    obtain ⟨i,s,hs,rfl⟩ := hx
    let U := AmbientModels.compactSL.map (rankLift C i)
    have hu : rankLift C i s ∈ U := ⟨s,three_ok s hs,rfl⟩
    have hb := bound_rank _ (rank_poly C i)
    have e := det_block_mul _ _ ((rankLift C i s)⁻¹).val hp (hc _ h)
    rw [Units.mul_inv,block_one] at e
    apply le_antisymm (det_bounded _ hp U hb _ hu (hc _ h))
    exact e.le.trans (mul_le_of_le_one_right (norm_nonneg _)
      (det_bounded _ hp U hb _ (U.inv_mem hu) (hc _ hi)))

#print axioms mixed_det

def CompactOrbit (L : Subgroup (GLPoints m ℂ)) (X : Square m) : Prop :=
  ∃ K : Set (Square m), IsCompact K ∧ ∀ g ∈ L, g.val * X * (g⁻¹).val ∈ K

private theorem countable_norm (E : Type) [NormedAddCommGroup E] : FirstCountableTopology E :=
  inferInstance

theorem orbit_intertwine (g : ℕ → L) (s : ℕ → ℝ) (Y : Square m)
    (hy : Tendsto (fun n => s n • (g n).val.val) atTop (𝓝 Y))
    (X : Square m) (hx : CompactOrbit L X) : ∃ Z, Y * X = Z * Y := by
  have : FirstCountableTopology (Square m) := countable_norm _
  obtain ⟨K,hK,h⟩ := hx
  obtain ⟨Z,_,b,hb,hz⟩ := hK.tendsto_subseq (fun n => h _ (g n).property)
  have he := hy.comp hb.tendsto_atTop
  refine ⟨Z,tendsto_nhds_unique (he.mul tendsto_const_nhds) ((hz.mul he).congr ?_)⟩
  intro i
  simp only [Function.comp_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

#print axioms orbit_intertwine

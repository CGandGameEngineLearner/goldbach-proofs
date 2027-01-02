import Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
namespace LiuGlobalTransfer
open ResearchSupport.Defs.Ramanujan TMA
set_option maxHeartbeats 2000000
theorem localIntegralCompact (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : Place F) (V : ValuationSubring (B F))
    (hv : V.comap (algebraMap F (B F)) = v.val) :
    let D := Subfield.closure (closure (Set.range (emb V)))
    IsCompact ((O V).comap D.subtype : Set D) := by
  intro D
  have closed : (D : Set (E V)) = closure (Set.range (emb V)) := by
    have ee : (D : Set (E V)) ⊆ ((emb V).fieldRange.topologicalClosure : Set (E V)) :=
      Subfield.closure_le.mpr (by exact Set.Subset.rfl)
    exact Set.Subset.antisymm ee Subfield.subset_closure
  obtain ⟨C,hC,bound⟩ := box v V hv (ZMod p)
  have inC : (D : Set (E V)) ∩ (O V : Set (E V)) ⊆ C := by
    rintro x ⟨hx,hO⟩
    rw [closed] at hx
    by_contra notC
    obtain ⟨_,⟨ha,hb⟩,a,rfl⟩ := mem_closure_iff.mp hx
      ((O V : Set (E V)) ∩ Cᶜ) ((Valued.isOpen_valuationSubring (E V)).inter hC.isClosed.isOpen_compl)
      ⟨hO,notC⟩
    exact hb (bound a ((memV v V hv a).mp ha))
  have dc : IsClosed (D : Set (E V)) := closed.symm ▸ isClosed_closure
  have oc : IsClosed (O V : Set (E V)) := Valued.isClosed_valuationSubring (E V)
  have compact := hC.of_isClosed_subset (dc.inter oc) inC
  rw [Subtype.isCompact_iff]
  convert compact using 1
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,ha⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨x,hx⟩,hy,rfl⟩
#print axioms localIntegralCompact
end LiuGlobalTransfer

namespace LiuGlobalTransfer
open IsLocalRing
theorem compactValuationPID {D : Type} [Field D] [TopologicalSpace D]
    [IsTopologicalRing D] (O : ValuationSubring D) (ho : IsOpen (O : Set D))
    (hc : IsCompact (O : Set D)) : IsPrincipalIdealRing O := by
  classical
  letI : CompactSpace O := isCompact_iff_compactSpace.mp hc
  letI : IsTopologicalRing O := inferInstanceAs (IsTopologicalRing O.toSubring)
  have basic (x : O) (hx : x ≠ 0) : IsOpen (Ideal.span {x} : Set O) := by
    have h : (Ideal.span {x} : Set O) = (fun y : O => y.val * x.val⁻¹) ⁻¹' (O : Set D) := by
      ext y
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      have nz : x.val ≠ 0 := fun e => hx (Subtype.ext e)
      constructor
      · rintro ⟨z,rfl⟩
        change x.val * z.val * x.val⁻¹ ∈ O
        rw [mul_comm x.val, mul_assoc,mul_inv_cancel₀ nz,mul_one]
        exact z.property
      · intro hy
        refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
        change y.val = x.val * (y.val * x.val⁻¹)
        rw [mul_left_comm, mul_inv_cancel₀ nz,mul_one]
    rw [h]
    exact ho.preimage (continuous_subtype_val.mul continuous_const)
  constructor
  intro I
  by_cases hz : I = ⊥
  · rw [hz]; infer_instance
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  have oi : IsOpen (I : Set O) :=
    AddSubgroup.isOpen_mono (H₁ := (Ideal.span {a}).toAddSubgroup)
      (H₂ := I.toAddSubgroup) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) (basic a hne)
  have ci : IsCompact (I : Set O) := (I.toAddSubgroup.isClosed_of_isOpen oi).isCompact
  let T := {x : O // x ∈ I ∧ x ≠ 0}
  let U := fun x : T => (Ideal.span {x.val} : Set O)
  have cover : (I : Set O) ⊆ ⋃ x : T, U x := by
    intro x hx
    by_cases he : x = 0
    · exact Set.mem_iUnion.mpr ⟨⟨a,ha,hne⟩,he.symm ▸ (Ideal.span {a}).zero_mem⟩
    exact Set.mem_iUnion.mpr ⟨⟨x,hx,he⟩,Ideal.subset_span (Set.mem_singleton x)⟩
  obtain ⟨S,hs⟩ := ci.elim_finite_subcover U (fun x => basic x.val x.property.2) cover
  apply IsBezout.isPrincipal_of_FG
  refine ⟨S.image (fun x => x.val),le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property.1
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hy)) hxy
#print axioms compactValuationPID
end LiuGlobalTransfer

namespace LiuGlobalTransfer
open ResearchSupport.Defs.Ramanujan TMA IsLocalRing
open scoped Pointwise
theorem compactLocalHenselian (R : Type) [CommRing R] [IsDomain R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] [CompactSpace R]
    [IsDiscreteValuationRing R] : HenselianLocalRing R := by
  let m := maximalIdeal R
  haveI : IsAdicComplete m R := by
    refine { prec' := ?_ }
    intro f hf
    let S := fun n : ℕ => f n +ᵥ ((m ^ n : Ideal R) : Set R)
    have mono (n : ℕ) : S (n+1) ⊆ S n := by
      apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
      simpa [S] using (hf n.le_succ).symm
    have closed (n : ℕ) : IsClosed (S n) :=
      (IsNoetherianRing.isClosed_ideal (m ^ n)).vadd (f n)
    obtain ⟨x,hx⟩ := (closed 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S mono (by simp [S]) closed
    refine ⟨x,fun n => ?_⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_iInter.mp hx n
    simpa [SModEq.sub_mem] using hy
  exact { is_henselian := fun f hf a h u =>
    HenselianRing.is_henselian (I := m) f hf a h (u.map (Ideal.Quotient.mk m)) }

theorem localRingProperties (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : Place F) (V : ValuationSubring (B F))
    (hv : V.comap (algebraMap F (B F)) = v.val) :
    let D := Subfield.closure (closure (Set.range (emb V)))
    let A := (O V).comap D.subtype
    IsDiscreteValuationRing A ∧ HenselianLocalRing A ∧ Finite (ResidueField A) := by
  intro D A
  letI : IsTopologicalRing D := inferInstanceAs (IsTopologicalRing D.toSubring)
  have ho : IsOpen (A : Set D) :=
    (Valued.isOpen_valuationSubring (E V)).preimage continuous_subtype_val
  have hc : IsCompact (A : Set D) := localIntegralCompact p F v V hv
  letI : IsTopologicalRing A := inferInstanceAs (IsTopologicalRing A.toSubring)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hc
  letI : IsPrincipalIdealRing A := compactValuationPID A ho hc
  letI : IsDiscreteValuationRing v.val := v.property
  haveI : IsDiscreteValuationRing A := by
    refine { not_a_field' := ?_ }
    obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (IsDiscreteValuationRing.not_a_field v.val)
    let y : D := ⟨emb V x.val, Subfield.subset_closure (subset_closure (Set.mem_range_self _))⟩
    let z : A := ⟨y,(memV v V hv x.val).mpr x.property⟩
    have zn : z ≠ 0 := by
      intro h
      have t : emb V x.val = 0 := congrArg (fun w : A => w.val.val) h
      exact nz (Subtype.ext ((emb V).injective (t.trans (map_zero _).symm)))
    have hZ : z ∈ maximalIdeal A := by
      rw [← A.coe_mem_nonunits_iff, A.mem_nonunits_iff_or]
      right
      rw [← v.val.coe_mem_nonunits_iff,v.val.mem_nonunits_iff_or] at hx
      intro hy
      apply hx.resolve_left (fun e => nz (Subtype.ext e))
      rw [← memV v V hv,map_inv₀]
      exact hy
    exact fun h => zn (Ideal.mem_bot.mp (h ▸ hZ))
  exact ⟨inferInstance,compactLocalHenselian A,inferInstance⟩
#print axioms localRingProperties
end LiuGlobalTransfer

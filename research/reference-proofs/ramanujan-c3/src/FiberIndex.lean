import StabRep
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
open scoped Classical
noncomputable section
variable {A : Type} [Group A] (Γ Ξ K L : Subgroup A) {d : ℕ} (t : Fin d → A)


theorem fiber_index (hz : Ξ ≤ Subgroup.center A) (hl : L ≤ K) (ht : ∀ i, t i ∈ K)
    (hi : ∀ i j, (t i)⁻¹*t j ∈ L → i = j) (he : ∀ u ∈ K, ∃ i, (t i)⁻¹*u ∈ L) :
    fiberCount Γ Ξ L t = (L.comap (cellStab Γ Ξ K).subtype).index := by
  let B := cellStab Γ Ξ K
  let M := L.comap B.subtype
  let S := Finset.univ.filter (fun i => cell Γ Ξ L 1 (t i))
  have hs (i) : i ∈ S ↔ ∃ a : B, (t i)⁻¹*a.val ∈ L := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,cell_stab_rep Γ Ξ K L hz hl _ (ht i)]
    rfl
  choose r hr using fun q : B ⧸ M => he q.out.val q.out.property.2
  let f : B ⧸ M → S := fun q => ⟨r q,(hs _).mpr ⟨q.out,hr q⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q e
      have h := (rep_relation L t hi _ _ _ _ (hr p) (hr q)).mp (congrArg Subtype.val e)
      have h' : p.out⁻¹ * q.out ∈ M := h
      simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr h')
    · intro i
      obtain ⟨a,ha⟩ := (hs _).mp i.property
      let q : B ⧸ M := a
      refine ⟨q,Subtype.ext ?_⟩
      exact (rep_relation L t hi _ _ _ _ (hr q) ha).mpr
        (show q.out⁻¹*a ∈ M from QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  change S.card = Nat.card (B ⧸ M)
  exact (by simpa using h.symm)

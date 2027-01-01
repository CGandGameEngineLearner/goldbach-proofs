import RadicalCover
open Topology MvPolynomial Filter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F L : Type} [Field F] [Field L] {n : ℕ}
    (H : GroupModel F n) [TopologicalSpace L] [IsTopologicalRing L]

lemma continuous_model [Algebra F L] (p : Reg n F) :
    Continuous (fun g : MatGroup n L => eval₂ (algebraMap F L) (entriesInv g) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    apply hp.mul
    rcases i with ⟨b,i,j⟩
    cases b
    · exact Units.continuous_coe_inv.matrix_elem i j
    · exact Units.continuous_val.matrix_elem i j

lemma closed_model [Algebra F L] [T1Space L] :
    IsClosed (H.points L : Set (MatGroup n L)) := by
  have e : (H.points L : Set (MatGroup n L)) =
      ⋂ p ∈ H.equations, {g | eval₂ (algebraMap F L) (entriesInv g) p = 0} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact H.cut L g
  rw [e]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (continuous_model p) continuous_const

lemma compact_integralGL [T2Space L] (O : ValuationSubring L) (hc : IsCompact (O : Set L)) :
    IsCompact (integralGL O n : Set (MatGroup n L)) := by
  let M := Matrix (Fin n) (Fin n) L
  let S : Set M := {x | ∀ i j, x i j ∈ O}
  have hs : IsCompact S := by
    have ht : IsCompact (Set.univ.pi (fun _ : Fin n =>
        Set.univ.pi (fun _ : Fin n => (O : Set L)))) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hc
    have he : S = Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => (O : Set L))) := by
      ext x
      exact ⟨fun h i _ j _ => h i j,fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
    rw [he]
    exact ht
  have hm : IsCompact (S ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' S)) :=
    hs.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hs)
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hm

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k in
theorem compact_level (v : Place F) : IsCompact (H.level v : Set (H.localPoints v)) := by
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  have hc := Conjectures.GeneralizedRamanujan.CompactLocalIntegers k F v
  exact (closed_model H (L := LocalField v)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (compact_integralGL (n := n) (LocalIntegers v) hc)

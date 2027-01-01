import Moved164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable {m : ℕ} [Group W]
namespace WeylAction
variable (P : WeylAction r W) (t : Fin r → Circle) (D : Lattice r →ₗ[ℤ] Lattice m)


theorem dense_regular (he : P.EffectiveModulo D) :
    Dense {u | P.Regular (slice164 t D u)} := by
  let M := fun w : W => {u | P.act w (slice164 t D u) ≠ slice164 t D u}
  have h (s : Finset W) (hs : 1 ∉ s) : Dense {u | ∀ w ∈ s, u ∈ M w} := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      have hn : w ≠ 1 := fun e => hs (by simp [e])
      have ho : IsOpen (M w) :=
        isOpen_ne_fun ((P.cont w).comp (slice_cont t D)) (slice_cont t D)
      apply ((P.dense_moved t D he w hn).inter_of_isOpen_left
        (ih (fun e => hs (Finset.mem_insert_of_mem e))) ho).mono
      rintro u ⟨hu,hv⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | h'
      · exact hu
      · exact hv j h'
  apply (h (Finset.univ.erase 1) (Finset.notMem_erase _ _)).mono
  intro u hu w hw
  exact Classical.byContradiction fun hn => hu w (Finset.mem_erase.mpr
    ⟨hn,Finset.mem_univ w⟩) hw

theorem regular_slice (he : P.EffectiveModulo D) {O : Set (SatTorus r)}
    {u : Fin m → Circle} (ho : O ∈ 𝓝 (slice164 t D u)) :
    ∃ y ∈ O, P.Regular y ∧ dualStar y = y ∧
      ∀ a, D a = 0 → monomial y a = frequency a t := by
  obtain ⟨v,hv,hm⟩ := (P.dense_regular t D he).inter_nhds_nonempty
    ((slice_cont t D).continuousAt.preimage_mem_nhds ho)
  refine ⟨slice164 t D v,hm,hv,unitPoint_fixed _,?_⟩
  intro a ha
  change powerFn a _ = _
  rw [slice_freq,ha,show frequency (0 : Lattice m) v = 1 by
    simp [frequency,powerFn,monomial],mul_one]
#print axioms regular_slice

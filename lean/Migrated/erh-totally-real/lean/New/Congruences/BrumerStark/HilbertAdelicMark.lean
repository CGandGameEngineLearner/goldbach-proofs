import New.Congruences.BrumerStark.HilbertAdelicLattice
import Lib.Adelic.Unitary.Defs

/-!
# The marked finite adelic frame of a Γ₁(N) Hilbert form

A last row modulo the level ideal gives an open subgroup of the finite adelic general
linear group. Right translation by this subgroup fixes the rational lattice and its marking.
-/

open New NumberField Matrix Set
open scoped Classical Pointwise

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] {n : Type} [Fintype n] [DecidableEq n]

private theorem integralRows_vecMul {k : GL n (𝔸f F)} (hk : k ∈ intGL n (Ô F))
    {y : n → 𝔸f F} (hy : y ∈ hilbertIntegralRows F n) : y ᵥ* k.val ∈ hilbertIntegralRows F n :=
  fun j ↦ (Ô F).sum_mem fun i _ ↦ (Ô F).mul_mem (hy i) ((mem_intGL.mp hk).1 i j)

private theorem levelRows_vecMul {k : GL n (𝔸f F)} (hk : k ∈ intGL n (Ô F))
    {N : Ideal (𝓞 F)} {y : n → 𝔸f F} (hy : y ∈ N • hilbertIntegralRows F n) :
    y ᵥ* k.val ∈ N • hilbertIntegralRows F n := by
  refine Submodule.smul_induction_on (p := fun y ↦ y ᵥ* k.val ∈ N • hilbertIntegralRows F n) hy ?_ ?_
  · intro a ha z hz
    rw [smul_vecMul]
    exact Submodule.smul_mem_smul ha (integralRows_vecMul hk hz)
  · intro y z hy hz
    rw [add_vecMul]
    exact add_mem hy hz

/-- The Γ₁ subgroup fixing the row e modulo N. For GL₂ the Hilbert marking is e = (0,1). -/
noncomputable def hilbertFrameLevel (N : Ideal (𝓞 F)) (e : n → 𝔸f F) : Subgroup (GL n (𝔸f F)) :=
  Subgroup.ofDiv {k | k ∈ intGL n (Ô F) ∧ e ᵥ* k.val - e ∈ N • hilbertIntegralRows F n}
    (by exact ⟨1, one_mem _, by simp⟩) (by
      intro g hg k hk
      refine ⟨div_mem hg.1 hk.1, ?_⟩
      have h := levelRows_vecMul ((intGL n (Ô F)).inv_mem hk.1) (sub_mem hg.2 hk.2)
      simpa [sub_sub_sub_cancel_right, sub_vecMul, vecMul_vecMul, div_eq_mul_inv, ← Units.val_mul] using h)

/-- The Γ₁ subgroup is open for every nonzero ideal of the number field. -/
theorem isOpen_hilbertFrameLevel (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) (e : n → 𝔸f F) :
    (hilbertFrameLevel N e).IsOpen := by
  let L := hilbertIntegralRows F n
  have hopen : IsOpen (L : Set (n → 𝔸f F)) := by
    change IsOpen {v : n → 𝔸f F | ∀ j, v j ∈ Ô F}
    simpa only [Set.pi, Set.mem_univ, forall_const, SetLike.mem_coe] using
      isOpen_set_pi (Set.finite_univ (α := n)) (fun _ _ ↦ isOpen_Ô (E := F))
  let u := (isUnit_natCast_finAdele (E := F) (mt Ideal.absNorm_eq_zero_iff.mp hN)).unit
  have hlevel : IsOpen (N • L).carrier := by
    apply (N • L).toAddSubgroup.isOpen_of_mem_nhds
    apply Filter.mem_of_superset (((Homeomorph.smul u).isOpenMap _ hopen).mem_nhds
      ⟨0, L.zero_mem, smul_zero _⟩)
    rintro _ ⟨z, hz, rfl⟩
    convert! Submodule.smul_mem_smul (Ideal.absNorm_mem N) hz using 1
    ext1; simp [u, Pi.smul_apply, Units.smul_def, Algebra.smul_def]
  exact (isOpen_intGL isOpen_Ô).inter (hlevel.preimage
    (show Continuous (fun k : GL n (𝔸f F) ↦ e ᵥ* k.val - e) by fun_prop))

/-- Integral right translation preserves the rational lattice. -/
theorem hilbertFrameLattice_mul (g k : GL n (𝔸f F)) (hk : k ∈ intGL n (Ô F)) :
    hilbertFrameLattice (g * k) = hilbertFrameLattice g := by
  ext x
  change _ ᵥ* (g * k).val ∈ hilbertIntegralRows F n ↔ _ ᵥ* g.val ∈ hilbertIntegralRows F n
  rw [Units.val_mul, ← vecMul_vecMul]
  exact ⟨fun h ↦ by simpa only [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_right, Units.val_one, vecMul_one] using
    integralRows_vecMul ((intGL n (Ô F)).inv_mem hk) h, integralRows_vecMul hk⟩

/-- Any lifts of the marked row in the frames g and gk differ in N times the same rational lattice. -/
theorem hilbert_mark_right_congr {N : Ideal (𝓞 F)} (hN : N ≠ ⊥)
    {e : n → 𝔸f F} (g k : GL n (𝔸f F)) (hk : k ∈ hilbertFrameLevel N e) {x x' : n → F}
    (hx : hilbertFrameCoordinates g x - e ∈ N • hilbertIntegralRows F n)
    (hx' : hilbertFrameCoordinates (g*k) x' - e ∈ N • hilbertIntegralRows F n) :
    x - x' ∈ N • hilbertFrameLattice g := by
  rw [← hilbertFrameLattice_mul g k hk.1, hilbert_frame_mem_level_iff _ hN, map_sub]
  have h := add_mem (levelRows_vecMul hk.1 hx) hk.2
  have hxk : hilbertFrameCoordinates (g*k) x - e ∈ N • hilbertIntegralRows F n := by
    simpa [hilbertFrameCoordinates, sub_vecMul, vecMul_vecMul] using h
  simpa using sub_mem hxk hx'

end ERH.DKRibet

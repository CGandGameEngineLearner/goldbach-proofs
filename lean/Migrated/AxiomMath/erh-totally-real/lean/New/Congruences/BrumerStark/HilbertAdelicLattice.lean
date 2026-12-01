import Lib.Adelic.Adeles.Basic
import Lib.General.Groups.CongruenceSubgroups

/-!
# The rational lattice and level marking of a Hilbert adelic frame

The rational rows whose product with the finite adelic frame is integral form the lattice
of that frame. Every adelic integral row has a rational representative modulo the actual
level ideal. Two representatives differ in that ideal times the rational lattice.
-/

open New NumberField Matrix Set
open scoped Classical Pointwise

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] {n : Type} [Fintype n] [DecidableEq n]

/-- Rows integral at every finite place. -/
def hilbertIntegralRows (F n : Type) [Field F] [NumberField F] : Submodule (𝓞 F) (n → 𝔸f F) where
  carrier := {y | ∀ j, y j ∈ Ô F}
  add_mem' hu hv j := (Ô F).add_mem (hu j) (hv j)
  zero_mem' _ := (Ô F).zero_mem
  smul_mem' a _ hu j := (Ô F).mul_mem (coe_mem_Ô a) (hu j)

/-- Finite adelic coordinates of a rational row in a frame. -/
noncomputable def hilbertFrameCoordinates (g : GL n (𝔸f F)) :
    (n → F) →ₗ[F] (n → 𝔸f F) where
  toFun x := (algebraMap F (𝔸f F) ∘ x) ᵥ* g.val
  map_add' x y := by
    rw [← add_vecMul]; congr 1; ext; simp
  map_smul' a x := by
    rw [RingHom.id_apply, ← smul_vecMul]; congr 1; ext; simp [Algebra.smul_def]

/-- The integral lattice on the rational row space selected by the finite adelic frame. -/
noncomputable def hilbertFrameLattice (g : GL n (𝔸f F)) : Submodule (𝓞 F) (n → F) :=
  (hilbertIntegralRows F n).comap ((hilbertFrameCoordinates g).restrictScalars (𝓞 F))

private theorem dense_hilbertFrameCoordinates (g : GL n (𝔸f F)) :
    DenseRange (hilbertFrameCoordinates g) := by
  have dense := DenseRange.piMap fun _ : n ↦ denseRange_algebraMap_finAdele (E := F)
  have hsurj : Function.Surjective (fun x : n → 𝔸f F ↦ x ᵥ* g.val) := fun x ↦
    ⟨x ᵥ* (g⁻¹).val, by simp [vecMul_vecMul]⟩
  exact hsurj.denseRange.comp dense (by fun_prop)

private theorem exists_hilbertFrame_approx (g : GL n (𝔸f F)) {m : ℕ} (hm : m ≠ 0) (y : n → 𝔸f F) :
    ∃ x : n → F, ∃ z ∈ hilbertIntegralRows F n, hilbertFrameCoordinates g x - y = (m : 𝓞 F) • z := by
  let L := hilbertIntegralRows F n
  have hopen : IsOpen (L : Set (n → 𝔸f F)) := by
    change IsOpen {v : n → 𝔸f F | ∀ j, v j ∈ Ô F}
    simpa only [Set.pi, Set.mem_univ, forall_const, SetLike.mem_coe] using
      isOpen_set_pi (Set.finite_univ (α := n)) (fun _ _ ↦ isOpen_Ô (E := F))
  let u := (isUnit_natCast_finAdele (E := F) hm).unit
  have hmul : IsOpen ((fun z : n → 𝔸f F ↦ u • z) '' (L : Set (n → 𝔸f F))) :=
    (Homeomorph.smul u).isOpenMap _ hopen
  obtain ⟨x, z, hz, hzx⟩ := (dense_hilbertFrameCoordinates g).exists_mem_open
    (hmul.preimage (continuous_id.sub continuous_const))
    (show ((fun v : n → 𝔸f F ↦ v - y) ⁻¹' ((fun z ↦ u • z) '' (L : Set _))).Nonempty from
      ⟨y, 0, L.zero_mem, by simp⟩)
  refine ⟨x, z, hz, hzx.symm.trans ?_⟩
  funext j
  simp [u, Units.smul_def, Algebra.smul_def]

/-- Reduction of the rational frame lattice is onto the reduction of the adelic integral
rows. This constructs the rational marking for any nonzero ideal, including nonprincipal levels. -/
theorem exists_hilbert_level_representative (g : GL n (𝔸f F)) {N : Ideal (𝓞 F)} (hN : N ≠ ⊥)
    {y : n → 𝔸f F} (hy : y ∈ hilbertIntegralRows F n) :
    ∃ x ∈ hilbertFrameLattice g, hilbertFrameCoordinates g x - y ∈ N • hilbertIntegralRows F n := by
  obtain ⟨x, z, hz, he⟩ := exists_hilbertFrame_approx g (mt Ideal.absNorm_eq_zero_iff.mp hN) y
  refine ⟨x, ?_, he ▸ Submodule.smul_mem_smul (Ideal.absNorm_mem N) hz⟩
  change hilbertFrameCoordinates g x ∈ hilbertIntegralRows F n
  exact (sub_add_cancel (hilbertFrameCoordinates g x) y ▸
    (hilbertIntegralRows F n).add_mem (he ▸ (hilbertIntegralRows F n).smul_mem _ hz) hy)

/-- Rational rows satisfy the same ideal congruences detected by their finite adelic
coordinates, even when the level is nonprincipal. -/
theorem hilbert_frame_mem_level_iff (g : GL n (𝔸f F)) {N : Ideal (𝓞 F)} (hN : N ≠ ⊥)
    (x : n → F) :
    x ∈ N • hilbertFrameLattice g ↔ hilbertFrameCoordinates g x ∈ N • hilbertIntegralRows F n := by
  let L := hilbertIntegralRows F n
  let Λ := hilbertFrameLattice g
  let c := (hilbertFrameCoordinates g).restrictScalars (𝓞 F)
  change x ∈ N • Λ ↔ c x ∈ N • L
  constructor
  · intro hx
    have hle : (N • Λ).map c ≤ N • L := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl (Submodule.map_comap_le ..)
    exact hle ⟨x, hx, rfl⟩
  · intro hx
    let m := N.absNorm
    have hm : m ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hN
    have lift (y : n → 𝔸f F) (hy : y ∈ N • L) :
        ∃ t ∈ N • Λ, ∃ z ∈ L, c t - y = (m : 𝓞 F) • z := by
      refine Submodule.smul_induction_on
        (p := fun y ↦ ∃ t ∈ N • Λ, ∃ z ∈ L, c t - y = (m : 𝓞 F) • z) hy ?_ ?_
      · intro a ha y hy
        obtain ⟨t, z, hz, ht⟩ := exists_hilbertFrame_approx g hm y
        have htΛ : t ∈ Λ := by
          change hilbertFrameCoordinates g t ∈ L
          exact (sub_add_cancel (hilbertFrameCoordinates g t) y ▸ L.add_mem (ht ▸ L.smul_mem _ hz) hy)
        refine ⟨a • t, Submodule.smul_mem_smul ha htΛ, a • z, L.smul_mem _ hz, ?_⟩
        rw [map_smul, ← smul_sub, show c t - y = _ from ht, smul_comm]
      · intro y y' ih ih'
        obtain ⟨t, ht, z, hz, he⟩ := ih
        obtain ⟨t', ht', z', hz', he'⟩ := ih'
        refine ⟨t+t', add_mem ht ht', z+z', add_mem hz hz', ?_⟩
        rw [map_add, add_sub_add_comm, he, he', smul_add]
    obtain ⟨t, ht, z, hz, he⟩ := lift (c x) hx
    let u : n → F := (m : F)⁻¹ • (t - x)
    have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hu : (m : 𝓞 F) • u = t - x := by
      ext j; simp [u, Pi.smul_apply, Algebra.smul_def, field]
    have hcu : c u = z := by
      have hh : (m : 𝓞 F) • c u = (m : 𝓞 F) • z := by rw [← map_smul, hu, map_sub, he]
      funext j
      exact (isUnit_natCast_finAdele hm).mul_left_cancel (by simpa [Algebra.smul_def] using congrFun hh j)
    have huΛ : u ∈ Λ := (show c u ∈ L from hcu ▸ hz)
    have hx' := Submodule.smul_mem_smul (Ideal.absNorm_mem N) huΛ
    rw [hu] at hx'
    exact (sub_sub_cancel t x) ▸ (N • Λ).sub_mem ht hx'

end ERH.DKRibet

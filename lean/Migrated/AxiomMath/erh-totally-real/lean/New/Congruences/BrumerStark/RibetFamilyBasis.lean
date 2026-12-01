import New.Congruences.BrumerStark.RibetOrdinaryBasis
import New.Congruences.BrumerStark.RibetHenselRoots

/-! # A single ordered global basis for the ordinary Hilbert family -/

namespace ERH.DKRibet

open Matrix

variable {G f v K T W : Type*} [Group G] [Field K] [CommRing T] [HenselianLocalRing T]
  [CommRing W] [Nontrivial W]

/-- The four global eigenbasis inputs of `hilbert_ribet_class` and the two unit entries in
each local first column, all from the same ordered Hensel roots and ordinary lines.
The coefficient embeddings may factor through different components of T. -/
theorem ordered_family_basis (ρ : f → G →* GL (Fin 2) K) (τ : G)
    (M : v → f → GL (Fin 2) K)
    (hmove : ∀ j i, τ ∉ ordinaryLineStabilizer (ρ i) (K ∙ ((M j i).val.col 0)))
    (e : T →+* (f → K)) (φ : T →+* W) (t d : T) (a b : Tˣ)
    (hu : IsUnit ((a : T) - b)) (ht : φ t = φ a + φ b) (hd : φ d = φ a * φ b)
    (htr : ∀ i, ((ρ i τ).val).trace = e t i) (hdet : ∀ i, ((ρ i τ).val).det = e d i) :
    ∃ (x y : Tˣ) (U : GL (Fin 2) (f → K)), IsUnit ((x : T) - y) ∧ φ x = φ a ∧ φ y = φ b ∧
      (U⁻¹).val * Matrix.piRingEquiv.symm (fun i ↦ (ρ i τ).val) * U.val =
        !![e x, 0; 0, e y] ∧
      ∀ j, ∀ k : Fin 2, IsUnit ((U⁻¹ * (GeneralLinearGroup.piEquiv (fun _ : f ↦ K)).symm
        (M j)).val k 0) := by
  classical
  obtain ⟨x,y,hadd,hmul,hgap,hx,hy⟩ := ordered_hecke_roots φ t d a b hu ht hd
  let ev (i : f) := (Pi.evalRingHom (fun _ : f ↦ K) i).comp e
  let eig (i : f) : Fin 2 → Kˣ := ![Units.map (ev i).toMonoidHom x, Units.map (ev i).toMonoidHom y]
  have hsep (i) : Function.Injective (fun k ↦ (eig i k : K)) := by
    have hxy : ev i (x:T) ≠ ev i (y:T) := sub_ne_zero.mp (by
      rw [← map_sub]
      exact (hgap.map (ev i)).ne_zero)
    intro k l heq
    fin_cases k <;> fin_cases l <;> first | rfl | exact (hxy heq).elim | exact (hxy heq.symm).elim
  have hroots (i) (j) : ((ρ i τ).val).charpoly.IsRoot (eig i j : K) := by
    have ht' : ((ρ i τ).val).trace = ev i (x:T) + ev i (y:T) := by
      rw [← map_add, hadd]; exact htr i
    have hd' : ((ρ i τ).val).det = ev i (x:T) * ev i (y:T) := by
      rw [← map_mul, hmul]; exact hdet i
    rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, ht', hd']
    fin_cases j <;> simp [eig] <;> ring
  choose u hU using fun i ↦ exists_labelled_eigenbasis (ρ i τ).val _ (hsep i) (hroots i)
  let U := (GeneralLinearGroup.piEquiv (fun _ : f ↦ K)).symm u
  refine ⟨x,y,U,hgap,hx,hy,?_,?_⟩
  · apply Matrix.piRingEquiv.injective
    ext i k l
    have hi : ((u i)⁻¹).val * (ρ i τ).val * (u i).val = diagonal (fun k ↦ (eig i k : K)) := by
      rw [Matrix.mul_assoc, hU, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul]
    change (Matrix.piRingEquiv ((U⁻¹).val * Matrix.piRingEquiv.symm (fun i ↦ (ρ i τ).val) * U.val) i) k l = _
    simp only [map_mul, Pi.mul_apply, RingEquiv.apply_symm_apply]
    change (((u i)⁻¹).val * (ρ i τ).val * (u i).val) k l = _
    rw [hi]
    fin_cases k <;> fin_cases l <;> simp [eig, ev, Matrix.diagonal]
  · intro j k
    apply Pi.isUnit_iff.2
    intro i
    change IsUnit (((u i)⁻¹ * M j i).val k 0)
    exact isUnit_iff_ne_zero.2 (ordinary_coordinates_ne_zero (ρ i) τ (u i) (M j i) (eig i)
      (hU i) (hmove j i) k)

end ERH.DKRibet

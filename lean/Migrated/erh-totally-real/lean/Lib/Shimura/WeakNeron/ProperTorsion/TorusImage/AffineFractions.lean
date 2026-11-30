import Lib.Shimura.WeakNeron.ProperTorsion.TorusImage.Weights
import Lib.Shimura.WeakNeron.ProperTorsion.TorusImage.Evaluation

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace New.WeakNeron.ProperTorsion.WtRat

theorem ev_specMap_top {R F : Type} [CommRing R] [CommRing F] (e : R →+* F)
    (h : ⊤ ≤ specMap e ⁻¹ᵁ ⊤) (u : Γ(Spec (.of R), ⊤)) :
    ev (specMap e) ⊤ h u = e ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom u) :=
  (ev_top (specMap e) h u).trans
    (congrArg (fun q => CommRingCat.Hom.hom q u)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e)))

theorem exists_frac_ev (R : Type) [CommRing R] (W : (Spec (.of R)).Opens) (s : Γ(Spec (.of R), W))
    (x : PrimeSpectrum R) (hx : x ∈ W) :
    ∃ α β : R, β ∉ x.asIdeal ∧ ∀ (F : Type) [Field F] (e : R →+* F) (h : ⊤ ≤ specMap e ⁻¹ᵁ W),
      WtRat.ev (specMap e) W h s * e β = e α := by
  have hT : IsAffineOpen (⊤ : (Spec (.of R)).Opens) := isAffineOpen_top (Spec (.of R))
  obtain ⟨f, hfW, hxf⟩ := hT.exists_basicOpen_le (V := W) ⟨x, hx⟩ trivial
  have hb : (Spec (.of R)).basicOpen f =
      PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom f) :=
    basicOpen_eq_of_affine' f
  have := hT.isLocalization_basicOpen f
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f)
    (((Spec (.of R)).presheaf.map (homOfLE hfW).op).hom s)
  set φ : Γ(Spec (.of R), ⊤) →+* R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom with hφ
  refine ⟨φ a * φ f, φ f ^ (n + 1), ?_, ?_⟩
  · intro hm
    rw [hb] at hxf
    exact hxf (x.isPrime.mem_of_pow_mem _ hm)
  · intro F _ e h
    by_cases h0 : e (φ f) = 0
    · simp [h0]
    have hD : ⊤ ≤ specMap e ⁻¹ᵁ (Spec (.of R)).basicOpen f := by
      intro y _
      rw [hb]
      change e (φ f) ∉ y.asIdeal
      intro hy
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy (Ne.isUnit h0))
    have key := congrArg (ev (specMap e) _ hD) ha
    rw [map_mul, ev_res (specMap e) hfW hD h s] at key
    have hv : ∀ u : Γ(Spec (.of R), ⊤),
        ev (specMap e) _ hD (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of R), (Spec (.of R)).basicOpen f) u) = e (φ u) :=
      fun u => (ev_res (specMap e) ((Spec (.of R)).basicOpen_le f) hD le_top u).trans
        (ev_specMap_top e le_top u)
    rw [hv, hv] at key
    simp only [map_pow] at key
    rw [map_pow, map_mul, pow_succ, ← _root_.mul_assoc, key]

end New.WeakNeron.ProperTorsion.WtRat

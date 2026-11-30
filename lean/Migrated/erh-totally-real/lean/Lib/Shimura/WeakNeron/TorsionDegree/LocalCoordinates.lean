import Lib.Shimura.WeakNeron.TorsionPolarization.AffineSection

/-! # Uniformly clearing affine coordinates in a finite cover of frames

On an affine frame of a line bundle the nonvanishing locus of the reference section
is principal. Ordinary localization thus clears each affine coordinate by a power
of the reference section, uniformly on a finite family of coordinates and frames.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace New.WeakNeron.TorsionDegree
open PointFn TorsionPolarization

variable {X : Scheme.{0}} {E : Type} [Field E] (p : Spec (.of E) ⟶ X)
  {ι : Type} (L : LineBundle X ι) {s : ι → PointFn X} (hs : L.IsSection s)
  {U : X.Opens} (hz : NonvanishingOn L s U) (hp : LandsIn p U)

include hs hp hz in
/-- A coordinate on the nonvanishing open, multiplied by a power of the frame
coefficient, extends to each affine frame containing the chosen field-valued point. -/
private theorem exists_regular_multiple (i : ι) (hWi : IsAffineOpen (L.opens i))
    (hi : LandsIn p (L.opens i)) (a : Γ(X,U)) :
    ∃ (n : ℕ) (v : PointFn X), v.IsRegularOn (L.opens i) ∧
      v (.of E) p = (s i (.of E) p)^n * ofSection a (.of E) p := by
  obtain ⟨w,hw⟩ := (hs.1 i).exists_ofSection
  have hDle : X.basicOpen w ≤ U := by
    intro x hx
    let t := X.fromSpecStalk x
    have hti := landsIn_fromSpecStalk ((X.basicOpen_le w) hx)
    have hD := landsIn_fromSpecStalk hx
    have hv := (landsIn_basicOpen hti w).mp hD
    rw [hw _ _ hti] at hv
    simpa only [t, landsIn_iff_mem, Scheme.fromSpecStalk_closedPoint] using (hz i _ t hti).mpr hv
  have hD : LandsIn p (X.basicOpen w) :=
    (landsIn_basicOpen hi w).mpr (by rw [hw _ _ hi]; exact (hz i _ _ hi).mp hp)
  let z := X.presheaf.map (homOfLE hDle).op a
  have := hWi.isLocalization_basicOpen w
  obtain ⟨⟨v,_,n,rfl⟩,hv⟩ := IsLocalization.surj (Submonoid.powers w) z
  have hres (y : Γ(X,L.opens i)) : evalSection p hD
      (algebraMap Γ(X,L.opens i) Γ(X,X.basicOpen w) y) = ofSection y (.of E) p :=
    (ofSection_eq hD _).symm.trans (ofSection_map y (homOfLE (X.basicOpen_le w)).op hD)
  have hz' : evalSection p hD z = ofSection a (.of E) p :=
    (ofSection_eq hD _).symm.trans (ofSection_map a (homOfLE hDle).op hD)
  have key := congrArg (evalSection p hD) hv
  rw [map_mul,hz',hres,hres] at key
  change ofSection a _ p * ofSection (w^n) _ p = ofSection v _ p at key
  rw [ofSection_eq hi, map_pow, ← ofSection_eq hi] at key
  refine ⟨n,ofSection v,isRegularOn_ofSection _, ?_⟩
  rw [← hw _ _ hi]
  exact key.symm.trans (mul_comm _ _)

include hs hp hz in
/-- Uniform local representatives of all coordinates with a single exponent independent
of the frame. Only frames containing `p` need to supply a representative at `p`. -/
theorem exists_uniform_regular_multiple {I J : Type} [Finite I] [Finite J] (W : I → ι)
    (hW : ∀ i, IsAffineOpen (L.opens (W i))) (a : J → Γ(X,U)) :
    ∃ N, ∀ i j, LandsIn p (L.opens (W i)) → ∃ v : PointFn X, v.IsRegularOn (L.opens (W i)) ∧
      v (.of E) p = (s (W i) (.of E) p)^N * ofSection (a j) (.of E) p := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  have h (ij : I × J) : ∃ n, LandsIn p (L.opens (W ij.1)) → ∃ v : PointFn X,
      v.IsRegularOn (L.opens (W ij.1)) ∧
      v (.of E) p = s (W ij.1) (.of E) p ^ n * ofSection (a ij.2) (.of E) p := by
    by_cases hi : LandsIn p (L.opens (W ij.1))
    · obtain ⟨n,hv⟩ := exists_regular_multiple p L hs hz hp _ (hW _) hi (a ij.2)
      exact ⟨n,fun _ ↦ hv⟩
    · exact ⟨0,fun h ↦ (hi h).elim⟩
  choose n hn using h
  let N := Finset.univ.sup n
  refine ⟨N,fun i j hi ↦ ?_⟩
  have hle : n (i,j) ≤ N := Finset.le_sup (f := n) (Finset.mem_univ _)
  obtain ⟨v,hv,he⟩ := hn (i,j) hi
  let t : PointFn X := fun A z ↦ s (W i) A z ^ (N - n (i,j)) * v A z
  refine ⟨t,fun A B φ z hz ↦ ?_, ?_⟩
  · simp only [t,hs.1 _ φ z hz,hv φ z hz,map_mul,map_pow]
  · dsimp [t]
    rw [he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

end New.WeakNeron.TorsionDegree

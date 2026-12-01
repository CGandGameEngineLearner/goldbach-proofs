import Lib.Shimura.WeakNeron.TorsionDegree.ProperSections
import Lib.Shimura.WeakNeron.TorsionDegree.LocalCoordinates
import Lib.Shimura.WeakNeron.TorsionDegree.PowerComparison

/-! # Uniform degree growth for a polarized self-map

The fixed section supplies affine coordinates, regular after multiplication by a
fixed power in each affine frame. The scalar comparing these sections under a
polarized self-map gives a common denominator of degree linear in the polarization
weight, with constants independent of the self-map.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace New.WeakNeron.TorsionDegree
open PointFn TorsionPolarization

/-- A polarized self-map scales chart coordinate degrees by at most an affine-linear
function of its weight, uniformly across all self-maps with this polarization. -/
theorem exists_polarized_coordinate_bound {k E : Type} [Field k] [PerfectField k] [Field E]
    [Algebra k E] {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) [IsProper π]
    (p : Spec (.of E) ⟶ X) (hpπ : p ≫ π = specMap (algebraMap k E))
    (hgen : ∀ W : X.Opens, (W : Set X).Nonempty → LandsIn p W)
    {ι I : Type} [Finite I] (L : LineBundle X ι) {s : ι → PointFn X} (hs : L.IsSection s)
    {U : X.Opens} (hz : NonvanishingOn L s U) (hpU : LandsIn p U)
    (W : I → ι) (hW : ∀ i, IsAffineOpen (L.opens (W i)))
    (hcov : IsOpenCover fun i ↦ L.opens (W i)) {m : ℕ} (a : Fin m → Γ(X,U))
    (r : Fin m → E) (hr : ∀ h, r h = ofSection (a h) _ p)
    [IsFractionRing (MvPolynomial.aeval r : MvPolynomial (Fin m) k →ₐ[k] E).range E] :
    ∃ A B : ℕ, ∀ (f : X ⟶ X) (e : E →ₐ[k] E), p ≫ f = specMap e.toRingHom ≫ p →
      ∀ q : ℕ, (L.pow q).picClass = (L.pull f).picClass →
        ∃ H : E, H ≠ 0 ∧ H ∈ coordinateSpace k r (A + B*q) ∧
          ∀ h, H * e (r h) ∈ coordinateSpace k r (A + B*q) := by
  classical
  let a' : Fin (m+1) → Γ(X,U) := Fin.cases 1 a
  let r' (h : Fin (m+1)) : E := ofSection (a' h) _ p
  let u (i : I) : E := s (W i) _ p
  obtain ⟨N, hN⟩ := exists_uniform_regular_multiple p L hs hz hpU W hW a'
  obtain ⟨A,B,c,d,hc,hd,hdeg⟩ := exists_proper_degree_bound π p hpπ r u
  refine ⟨A,B*N,fun f e he q hq ↦ ?_⟩
  have hfU : LandsIn (p ≫ f) U := he ▸ hpU.comp _
  have hu i (hi : LandsIn p (L.opens i)) : s i _ p ≠ 0 := ((hz i _ _ hi).mp hpU).ne_zero
  have hun j (hj : LandsIn (p ≫ f) (L.opens j)) : s j _ (p ≫ f) ≠ 0 := ((hz j _ _ hj).mp hfU).ne_zero
  obtain ⟨x,F,hx,hreg,hcmp⟩ := exists_power_comparison p f L q hq hs hu hun
  let H := c*d^(q*N)*x^N
  have reps (h : Fin (m+1)) : H * e (r' h) ∈ coordinateSpace k r (A + (B*N)*q) := by
    have hv := hdeg (q*N) (x^N * e (r' h))
    rw [show B*(q*N) = (B*N)*q by ac_rfl] at hv
    apply (show H * e (r' h) = c*d^(q*N)*(x^N * e (r' h)) by dsimp [H]; ring) ▸ hv
    intro V l _
    obtain ⟨i,hi⟩ := exists_landsIn_of_isOpenCover hcov l
    obtain ⟨j,hj⟩ := exists_landsIn_of_isOpenCover hcov (l ≫ f)
    have hpW {z : Spec (.of V) ⟶ X} {W' : X.Opens} (h : LandsIn z W') : LandsIn p W' :=
      hgen _ ⟨_, landsIn_iff_mem.mp h⟩
    have hi' := hpW hi
    have hj' := hpW hj
    have hjf : LandsIn (p ≫ f) (L.opens (W j)) := he ▸ hj'.comp _
    obtain ⟨v,hv,hev⟩ := hN j h hj'
    let g : PointFn X := fun A t ↦ F (W i) (W j) A t ^ N * v A (t ≫ f)
    refine ⟨i,_,g,hu _ hi',landsIn_inf.mpr ⟨hi,landsIn_preimage.mpr hj⟩,
      landsIn_inf.mpr ⟨hi',landsIn_preimage.mpr hjf⟩,?_,?_⟩
    · intro A B φ t ht
      have htj : LandsIn (t ≫ f) (L.opens (W j)) := landsIn_preimage.mp (landsIn_inf.mp ht).2
      simp only [g,Category.assoc,hreg _ _ φ t ht,hv φ _ htj,map_mul,map_pow]
    · have vals (z : PointFn X) (hz : z.IsRegularOn (L.opens (W j))) : z _ (p ≫ f) = e (z _ p) :=
        he ▸ hz (CommRingCat.ofHom e.toRingHom) p hj'
      change F (W i) (W j) _ p ^ N * v _ (p ≫ f) = (s (W i) _ p)^(q*N) * (x^N * e (r' h))
      rw [vals v hv, hev, map_mul,map_pow,← vals _ (hs.1 _)]
      change _ * (_ * e (r' h)) = _
      rw [← mul_assoc, ← mul_pow,hcmp _ _ hi' hjf,mul_pow,pow_mul,mul_assoc]
  have r0 : r' 0 = 1 := by simp [r',a',ofSection_eq hpU]
  refine ⟨H,mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hd)) (pow_ne_zero _ hx),
    by simpa only [r0,map_one,mul_one] using reps 0,fun h ↦ ?_⟩
  simpa [r',a',hr h] using reps h.succ

end New.WeakNeron.TorsionDegree

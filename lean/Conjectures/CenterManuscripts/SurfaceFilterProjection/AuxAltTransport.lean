import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltRead

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {f s a : K[X]} {j m k : ℕ} {u L p : K[X][X]} {t z b d n x y : R}

/-- A common residue lift for the two normalised orbit coordinates and the test.
Only the source parameter has to reflect divisibility. -/
theorem transport {J : Ideal R} : Transport f j k u L a p J t z n x y := by
  intro hf hk ht hz hu hL hs h
  obtain ⟨hu',hL',hp⟩ := h
  obtain ⟨s,_,hsu⟩ := hu.slope
  obtain ⟨r,hr,hsL⟩ := hL.slope
  have hr' : ¬ f ∣ r := by
    intro h
    apply hs
    rw [hr,pow_succ]
    exact mul_dvd_mul_left _ h
  let m := k+1-j
  have hm : j+m = k+1 := by unfold m;omega
  have hdiv : aeval t f^(j+m) ∣ val t n L := by rw [hm,hL'];exact dvd_mul_right _ _
  obtain ⟨A,b,hn⟩ := approximate hf ht hsL hr' hdiv
  rw [hn] at hu' hL'
  obtain ⟨U,P,hx,hx'⟩ := quotient ht hsu A (δ:=1) hm hu'
  obtain ⟨V,Q,hy,hy'⟩ := quotient ht hsL A (δ:=0) (by omega) hL'
  rw [hx,hy,test_rewrite] at hp
  obtain ⟨b',hb',h'⟩ := transfer_digit hf ht hz _ _ hp
  refine ⟨near z A f m b',read A f m 1 U s P z b',read A f m 0 V r Q z b',
    ⟨hx' z b',hy' z b',(test_rewrite ..).mpr h'⟩,?_⟩
  rw [hn,hx,hy]
  simp only [← Ideal.Quotient.eq] at hz hb' ⊢
  exact ⟨map_near _ hz hb' _ _ _,map_read _ hz hb' _ _ _ _ _ _ _,map_read _ hz hb' _ _ _ _ _ _ _⟩

end
end SFD.Alt

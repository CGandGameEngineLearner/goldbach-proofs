import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Halve
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicDescent
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Initial
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.EvenIdeal
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Field
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Units

/- Descent for the genus two curve. A putative noncuspidal point gives
   a pair of polynomials with a nonzero residue at 2. The sextic number
   field calculation gives a square at a root of F. In the six dimensional
   algebra the two complementary isotropic subspaces then give a halving
   relation among polynomials, which decreases the index at 2. -/

namespace X13.Cover

open Polynomial NumberField

private theorem no_disk
    {u : ℤ[X]} {v : ℚ[X]} {s : ℕ} (hp : Pair u v) (hd : Disk u v s) : False := by
  have hm : minpoly ℚ (theta : K) = F := z_min
  let _ : IsPrincipalIdealRing (𝓞 K) := principal hm z_fin
  induction s using Nat.strong_induction_on generalizing u v with
  | ind s ih =>
    have hs : IsSquare (aeval z (rat u)) :=
      square_element hm z_fin hp.1 (square_ideal hm hp)
    obtain ⟨q,h,l,a,hq,hh,hl,he,ha,hrel⟩ := halve hp (nonsquare_disk hp hd) hs
    obtain ⟨t,ht,hdt⟩ := disk_descent hp hd hq hh hl he ha hrel
    apply ih t ht _ hdt
    refine ⟨hq, hh, C a*rat u*rat q, ?_, ?_⟩
    · have hu' : (rat u).natDegree ≤ 2 := by rw [rat_deg]; exact hp.1.2
      have hq' : (rat q).natDegree ≤ 2 := by rw [rat_deg]; exact hq.2
      compute_degree!; omega
    · rw [hrel]
      ring

end X13.Cover

theorem Conjectures.CenterManuscripts.MazurThirteenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 → x = 0 ∨ x = (-1)) := by
  intro x y h
  by_contra! hn
  obtain ⟨u,v,s,hp,hd⟩ := X13.initial h hn.1 hn.2
  exact X13.Cover.no_disk hp hd


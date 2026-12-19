module

public import EHP.SexticShortArcStationarity
public import EHP.SixSevenSeededLine
public import EHP.Certificates.Generated.SmallUnseededDescent.Degree006
public import EHP.Certificates.Generated.SmallUnseededDescent.Degree007

@[expose] public section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.SmallUnseededDescent

namespace EHP

/-- A small line deficit bounds all coefficients from the quadratic term up to
degree 4. The location and diameter of the critical values are arbitrary. -/
theorem sextic_coefficients_of_small_deficit (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=6) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hs : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ 1173/1000 ∧ ‖p.coeff 3‖ ≤ 1073/1000 ∧ ‖p.coeff 4‖ ≤ 1219/1000 := by
  have hcenter : p.coeff 5=0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have init : CoefficientsWithin p 6 seeds6 := by
    intro j hj ht
    have he : seeds6.size=2 := by decide
    rw [he] at ht
    have hj' : j=1 := by omega
    subst j
    norm_num [seeds6, descentEntry, hcenter]
  have hs' : affineLineDeficit p w u ≤ ((73/100:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have st3 := step6_3.propagate_radial 6 seeds6 (73/100) (by norm_num)
    contour6_3 checked6_3 p hp hd hc w u hu hs' init
  have st2 : CoefficientsWithin p 6 bounds6_2 := step6_2.propagate_radial 6 bounds6_3 (73/100) (by norm_num)
    contour6_2 checked6_2 p hp hd hc w u hu hs' st3
  have size : bounds6_2.size=5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact (st2 4 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds6_2 4 ≤ 1173/1000 from by decide +kernel) |>.trans_eq (by norm_num))
  · exact (st2 3 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds6_2 3 ≤ 1073/1000 from by decide +kernel) |>.trans_eq (by norm_num))
  · exact (st2 2 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds6_2 2 ≤ 1219/1000 from by decide +kernel) |>.trans_eq (by norm_num))

/-- A small line deficit bounds all coefficients from the quadratic term up to
degree 5. The location and diameter of the critical values are arbitrary. -/
theorem septic_coefficients_of_small_deficit (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=7) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hs : affineLineDeficit p w u ≤ 367/500) :
    ‖p.coeff 2‖ ≤ 425/1000 ∧ ‖p.coeff 3‖ ≤ 271/1000 ∧ ‖p.coeff 4‖ ≤ 660/1000 ∧ ‖p.coeff 5‖ ≤ 853/1000 := by
  have hcenter : p.coeff 6=0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have init : CoefficientsWithin p 7 seeds7 := by
    intro j hj ht
    have he : seeds7.size=2 := by decide
    rw [he] at ht
    have hj' : j=1 := by omega
    subst j
    norm_num [seeds7, descentEntry, hcenter]
  have hs' : affineLineDeficit p w u ≤ ((367/500:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hs
  have st4 := step7_4.propagate_radial 7 seeds7 (367/500) (by norm_num)
    contour7_4 checked7_4 p hp hd hc w u hu hs' init
  have st3 := step7_3.propagate_radial 7 bounds7_4 (367/500) (by norm_num)
    contour7_3 checked7_3 p hp hd hc w u hu hs' st4
  have st2 : CoefficientsWithin p 7 bounds7_2 := step7_2.propagate_radial 7 bounds7_3 (367/500) (by norm_num)
    contour7_2 checked7_2 p hp hd hc w u hu hs' st3
  have size : bounds7_2.size=6 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (st2 5 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds7_2 5 ≤ 425/1000 from by decide +kernel) |>.trans_eq (by norm_num))
  · exact (st2 4 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds7_2 4 ≤ 271/1000 from by decide +kernel) |>.trans_eq (by norm_num))
  · exact (st2 3 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds7_2 3 ≤ 660/1000 from by decide +kernel) |>.trans_eq (by norm_num))
  · exact (st2 2 (by decide) (by rw [size]; decide)).trans
      (Rat.cast_le.mpr (show descentEntry bounds7_2 2 ≤ 853/1000 from by decide +kernel) |>.trans_eq (by norm_num))

end EHP

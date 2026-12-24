import Conjectures.Bsd.ClosureDotPort01.Dot1ContactAttained
import Conjectures.Bsd.ClosureShaPadRelativeDifferentStage

noncomputable section
namespace Dot1Sha.DigitContact
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} [Fact p.val.Prime]

theorem contact_of_digit_reduction (v w : FinEmb K p) (π : 𝓞 K)
    (hv : ‖v (π : K)‖ < 1)
    (hdigit : ∀ y : 𝓞 K, ∃ z : 𝓞 K, ‖w (z : K)‖ ≤ 1 ∧
      ‖(v (y : K) - w (y : K)) -
        (v (π : K) * v (z : K) - w (π : K) * w (z : K))‖ ≤
          ‖v (π : K) - w (π : K)‖) :
    (⨆ y : 𝓞 K, ‖v (y : K) - w (y : K)‖) = ‖v (π : K) - w (π : K)‖ := by
  obtain ⟨x, hx⟩ := Dot1ContactAttained.exists_max_contact v w
  let M := ‖v (x : K) - w (x : K)‖
  let D := ‖v (π : K) - w (π : K)‖
  have hMD : M ≤ D := by
    by_contra! h
    have hpos : 0 < M := lt_of_le_of_lt (norm_nonneg _) h
    obtain ⟨z,hz,hr⟩ := hdigit x
    let a := v (π : K) * (v (z : K) - w (z : K))
    let b := (v (π : K) - w (π : K)) * w (z : K)
    have ha : ‖a‖ < M := by
      dsimp [a]; rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hx z) (norm_nonneg _)).trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hv hpos)
    have hb : ‖b‖ < M := by
      dsimp [b]; rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt h
    have hab : a+b = v (π : K) * v (z : K) - w (π : K) * w (z : K) := by dsimp [a,b]; ring
    have hs : ‖a+b‖ < M := (PadicComplex.isNonarchimedean p.val a b).trans_lt (max_lt ha hb)
    rw [← hab] at hr
    let t := v (x : K) - w (x : K)
    have hc := (PadicComplex.isNonarchimedean p.val (t-(a+b)) (a+b)).trans_lt (max_lt (hr.trans_lt h) hs)
    have hbad : M < M := by simpa only [sub_add_cancel] using hc
    exact (lt_irrefl M) hbad
  apply le_antisymm (ciSup_le fun y => (hx y).trans hMD)
  exact le_ciSup (show BddAbove (Set.range fun y : 𝓞 K => ‖v (y : K)-w (y : K)‖) from ⟨M, by rintro _ ⟨y,rfl⟩; exact hx y⟩) π

end Dot1Sha.DigitContact

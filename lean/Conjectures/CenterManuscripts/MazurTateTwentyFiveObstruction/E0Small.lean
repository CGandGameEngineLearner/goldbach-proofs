import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0List

namespace M25.E0

def Initial (m n : ℤ) : Prop :=
  0 < m → 0 < n → m ≤ 256 →
    IsSquare (m*n*(m^2-5*m*n+5*n^2)) →
    normed ((m:ℚ) / n) ∈ window 4

instance (m n : ℤ) : Decidable (Initial m n) := by
  unfold Initial
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem start :
    ∀ j k : Fin 17,
      Initial ((k.val:ℤ)^2) ((j.val:ℤ)^2) ∧ Initial (5*(k.val:ℤ)^2) ((j.val:ℤ)^2) := by
  decide +kernel

lemma rootSmall {k : ℕ} (hk : (k:ℤ)^2 ≤ 256) : k < 17 := by
  by_contra! h
  have he : (17:ℤ) ≤ k := by exact_mod_cast h
  nlinarith

theorem cover8 : Covers (2^8) (window 4) := by
  intro u hu hh
  have hm := nump hu.1
  have hn := denp u
  have h := baseSquare hu
  have h' : IsSquare (u.num*(u.den:ℤ)*(u.num^2+(-5)*u.num*(u.den:ℤ)+5*(u.den:ℤ)^2)) := by
    simpa only [neg_mul,← sub_eq_add_neg] using h
  obtain ⟨j,k,hj,hk⟩ := intRoots hm hn (numDen u) h'
  unfold ht at hh
  norm_num at hh
  have hj' : j < 17 := rootSmall (by omega)
  have hk' : k < 17 := rootSmall (by omega)
  have H := start ⟨j,hj'⟩ ⟨k,hk'⟩
  have HI : Initial u.num (u.den:ℤ) := by
    rcases hk with e|e
    · rw [hj,e];exact H.1
    · rw [hj,e];exact H.2
  rw [fraction u]
  exact HI hm hn (by omega) h

end M25.E0

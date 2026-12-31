import Conjectures.TriangleLogSaving.Gj08.Base

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

namespace FrameCert

lemma prime {p : ℕ} (hl : 4900 ≤ p) (hu : p < 4900^2) (ho : p % 2 = 1)
    (ht : (wheel.all fun z => decide (p % z ≠ 0)) = true) : p.Prime := by
  apply (prime_iff_wheel hl hu ho).mpr
  rintro ⟨z,hz,hd⟩
  exact (of_decide_eq_true (List.all_eq_true.mp ht z hz)) (Nat.mod_eq_zero_of_dvd hd)

lemma composite {x : ℕ} (hx : 15999944 ≤ x) (hy : x < 16000000) : ¬(n-x).Prime := by
  have cert : ((List.range' 15999944 56).all fun a =>
      [2,3,5,7,11,13,17,37,107,109,157,431,479,709,1151,1579].any fun z =>
        decide (2 ≤ z ∧ z < n-a ∧ (n-a) % z = 0)) = true := by decide +kernel
  have ok := List.all_eq_true.mp cert x (List.mem_range'_1.mpr ⟨hx,hy⟩)
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp ok
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hz
  exact fun hp => (Nat.prime_def_lt'.mp hp).2 z h1 h2 (Nat.dvd_of_mod_eq_zero h3)

lemma edge {S Q : Finset ℕ} (hv : ∀ x ∈ Q, 8001000 ≤ x ∧ x < 15999900)
    (heq : S \ Q = B \ Q) {x : ℕ} (hx : x < 8001000 ∨ 15999900 ≤ x)
      (hx' : 8000000 ≤ x ∧ x < 16000000) : x ∈ S ↔ (n-x).Prime := by
    have hnv : x ∉ Q := by
      intro he
      have := hv x he
      omega
    have h := congrArg (fun F : Finset ℕ => x ∈ F) heq
    change (x ∈ S \ Q) = (x ∈ B \ Q) at h
    rw [mem_sdiff,mem_sdiff, B,mem_filter,memI] at h
    simpa only [hnv,not_false_eq_true,and_true,hx',true_and] using iff_of_eq h

end FrameCert

lemma frame {S : Finset ℕ} (hs : legal S) (hv : ∀ x ∈ V, 8001000 ≤ x ∧ x < 15999900) :
    (∀ x ∈ S, 8000001 ≤ x ∧ x ≤ 15999943) ∧
      8000001 ∈ S ∧ 15999943 ∈ S ∧ 8000019 ∈ S ∧ 15999925 ∉ S := by
  have border {x : ℕ} (hx : x < 8001000 ∨ 15999900 ≤ x)
      (hx' : 8000000 ≤ x ∧ x < 16000000) : x ∈ S ↔ (n-x).Prime :=
    FrameCert.edge hv hs.2.1 hx hx'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    have hi := memI.mp (hs.1 hx)
    constructor
    · by_contra! hn
      have hh := (border (by omega) hi).mp hx
      have he : x = 8000000 := by omega
      subst x
      exact (Nat.prime_def_lt'.mp hh).2 2 le_rfl (by decide) (by decide)
    · by_contra! hn
      exact FrameCert.composite hn hi.2 ((border (by omega) hi).mp hx)
  · exact (border (by decide) (by decide)).mpr
      (FrameCert.prime (by decide) (by decide) (by decide) (by decide +kernel))
  · exact (border (by decide) (by decide)).mpr
      (FrameCert.prime (by decide) (by decide) (by decide) (by decide +kernel))
  · exact (border (by decide) (by decide)).mpr
      (FrameCert.prime (by decide) (by decide) (by decide) (by decide +kernel))
  · intro h
    have hp := (border (by decide : 15999925 < 8001000 ∨ 15999900 ≤ 15999925) (by decide)).mp h
    exact (Nat.prime_def_lt'.mp hp).2 5 (by decide) (by decide) (by decide)

end JG8
end

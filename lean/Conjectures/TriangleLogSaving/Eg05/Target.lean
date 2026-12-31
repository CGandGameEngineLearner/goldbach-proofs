import Conjectures.TriangleLogSaving.Eg05.MatrixParity
import Conjectures.TriangleLogSaving.Eg05.PanelSample

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

structure Target (T n : ℕ) : Prop where
  low : T^16 ≤ 10*n
  high : n ≤ T^16
  mult : 4 ∣ n

variable {S T M B C k K n : ℕ} {z : ℤ} {s : Site C B} {u : Slot} {w : Walk}

lemma target_exists (hk : K < k) (hu : k ≤ 2*K) (hp : k.Prime) (h₂ : 2 < k)
    (hz : (8:ℤ) ∣ z) (hd : (k:ℤ) ∣ z)
    (hl : 2*(↑(K*T^16:ℕ):ℤ) ≤ 5*z)
    (hh : 5*z ≤ 3*(↑(K*T^16:ℕ):ℤ)) :
    ∃ n : ℕ, Target T n ∧ z = ↑(2*k*n:ℕ) := by
  have h₀ : 0 ≤ z := by omega
  have hv : (z.toNat:ℤ) = z := by omega
  have ha : 8 ∣ z.toNat := by omega
  have hb : k ∣ z.toNat := Int.natCast_dvd_natCast.mp (by rw [hv]; exact hd)
  have ho := hp.odd_of_ne_two h₂.ne'
  have hc : k.Coprime 8 := ho.coprime_two_right.pow_right 3
  obtain ⟨e,he⟩ := hc.mul_dvd_of_dvd_of_dvd hb ha
  have hu₀ : z = ↑(2*k*(4*e):ℕ) := hv.symm.trans
    (congrArg (fun j : ℕ => (j:ℤ)) (he.trans (by ring)))
  have h₁ : 2*(K*T^16) ≤ 5*(2*k*(4*e)) := by rw [hu₀] at hl; exact_mod_cast hl
  have h₃ : 5*(2*k*(4*e)) ≤ 3*(K*T^16) := by rw [hu₀] at hh; exact_mod_cast hh
  have h₄ : 0 < K := by omega
  refine ⟨4*e,⟨?_,?_,dvd_mul_right ..⟩,hu₀⟩
  · apply Nat.le_of_mul_le_mul_left _ h₄
    nlinarith only [h₁,Nat.mul_le_mul_right (4*e) hu]
  · apply Nat.le_of_mul_le_mul_left _ h₄
    nlinarith only [h₃,Nat.mul_le_mul_right (4*e) hk.le,Nat.zero_le (K*(4*e))]

lemma Site.mod_large (hk : k ∈ s.mods) : 2 < k := by
  have := s.yK
  have := s.wide
  have := (s.mod_size hk).1
  omega

lemma Site.Selected.number (h : s.Selected u w) :
    ∃ n : ℕ, Target s.T n ∧ (lift w.2).det = ↑(2*w.1*n:ℕ) := by
  obtain ⟨hk,hu,hp⟩ := s.mod_size h.mod
  obtain ⟨hl,hh⟩ := h.loc.det
  rw [s.slots_volume h.slot] at hl hh
  refine target_exists hk hu hp (s.mod_large h.mod) (parities h.color).det ?_ hl hh
  rw [←Oct.first]
  exact dvd_add (dvd_mul_of_dvd_right h.works.1.base _) (dvd_mul_of_dvd_right h.works.2.1.base _)

namespace Target
variable (h : Target T n) (r : Regime S M T)
include h

lemma floor : T^16 ≤ 10*n := h.low
lemma even : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h.mult)

include r
lemma max : n ≤ S^40000 := h.high.trans ((Nat.pow_le_pow_left r.hi 16).trans_eq (by ring))

lemma min : S^39980 ≤ n := by
  have he : 10*S^39980 ≤ S^(2499*16) := r.grow (by decide) (by decide)
  exact Nat.le_of_mul_le_mul_left
    (he.trans ((pow_mul _ _ _).le.trans ((Nat.pow_le_pow_left r.lo 16).trans h.low)))
    (by decide)

lemma big : S ≤ n := (Nat.le_pow (by decide)).trans (h.min r)

lemma at_least : 100 ≤ n := r.large.trans (h.big r)

end Target
end EG05
end

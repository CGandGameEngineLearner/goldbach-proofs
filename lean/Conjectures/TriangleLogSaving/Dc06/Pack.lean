import Conjectures.TriangleLogSaving.Dc06.Flow
import Conjectures.TriangleLogSaving.Dc06.Merge
import Conjectures.TriangleLogSaving.Dc06.Paths

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

theorem pack (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    (k : ℕ) (hk : k = load m N X V d δ u) (h : 0 < C*k) :
    ∃ v : ℕ → ℕ → ℕ, (∀ j < C*k, ∀ i ≤ 2*K, (v j i,v j (i+1)) ∈
      road m K Z N (L (j/k)) (R (j/k)) (j/k) i V d δ) ∧
      (∀ j < C*k, ∀ j' < C*k, ∀ i ≤ 2*K, j/k = j'/k → v j i = v j' i →
        v j (i+1) = v j' (i+1) → j=j') := by
  have hp := Nat.pos_of_mul_pos_left h
  have hc (c : ℕ) (hc' : c < C) :
      ∃ p : ℕ → ℕ → ℕ, (∀ j < k, ∀ i ≤ 2*K,
        (p j i,p j (i+1)) ∈ road m K Z N (L c) (R c) c i V d δ) ∧
        ∀ i ≤ 2*K, ∀ j < k, ∀ j' < k, p j i = p j' i → p j (i+1) = p j' (i+1) → j = j' := by
    have hs := (f.first c hc').2
    have ht := (f.last c hc').2
    obtain ⟨E,he,hf⟩ := flow (build g hs ht) hs ht c (by have := f.upper; omega)
    obtain ⟨p,hp,hu⟩ := paths (k := k) E (fun i hi => (he i hi).2.trans hk.symm) hf
    exact ⟨p,fun j hj i hi => (he i hi).1 (hp j hj i hi),hu⟩
  choose! p h1 h2 using hc
  have bd {j : ℕ} (hj : j < C*k) : j/k < C := (Nat.div_lt_iff_lt_mul hp).mpr hj
  refine ⟨fun j => p (j/k) (j % k),fun j hj => h1 _ (bd hj) _ (Nat.mod_lt j hp),?_⟩
  intro j hj a ha i hi he hv hw
  dsimp only at hv hw
  rw [he] at hv hw
  have hm := h2 _ (bd ha) i hi _ (Nat.mod_lt j hp) _ (Nat.mod_lt a hp) hv hw
  calc
    j = j % k + k*(j/k) := (Nat.mod_add_div j k).symm
    _ = a := by rw [he,hm,Nat.mod_add_div]

end Spill

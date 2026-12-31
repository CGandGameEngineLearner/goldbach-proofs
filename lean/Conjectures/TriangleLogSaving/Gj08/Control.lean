import Conjectures.TriangleLogSaving.Gj08.Radii
import Conjectures.TriangleLogSaving.Gj08.Unique

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

structure Geometry (v w f : Finset ℕ) where
  fromW : ∀ {x}, x ∈ w → x ∈ v ∧ ∃ y ∈ v, y % 1048576 = x % 1048576 ∧ rad y < rad x
  fromF : ∀ {d}, d ∈ f → ∃ x ∈ w, distAt x = d
  intoF : ∀ {x}, x ∈ w → distAt x ∈ f
  pts : List ℕ
  listed : ∀ x, x ∈ v ↔ x ∈ pts
  inside : pts.all (fun x => decide (8001000 ≤ x ∧ x < 15999900)) = true
  small : unique ((pts.filter fun x => decide (rad x < 6098602)).map fun x => x % 1048576) = true
  apart : unique ((pts.filter fun x => decide (skip x = 0)).map rad) = true
  clear : [15708537,14670873,15760333,14571951].all (fun x => pts.all fun y =>
    decide (rad y < rad x - 18 ∨ rad x ≤ rad y)) = true

namespace Geometry
lemma interiorV {v w f : Finset ℕ} (g : Geometry v w f) : ∀ x ∈ v, 8001000 ≤ x ∧ x < 15999900 := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp g.inside x ((g.listed x).mp hx))

lemma minRad {v w f : Finset ℕ} (g : Geometry v w f) {x : ℕ} (hx : x ∈ w) : 6098602 ≤ rad x := by
  obtain ⟨hv,y,hy,hr,hl⟩ := g.fromW hx
  by_contra! h
  have xk : x ∈ g.pts.filter (fun z => decide (rad z < 6098602)) := List.mem_filter.mpr ⟨(g.listed x).mp hv, decide_eq_true h⟩
  have yk : y ∈ g.pts.filter (fun z => decide (rad z < 6098602)) := List.mem_filter.mpr ⟨(g.listed y).mp hy, decide_eq_true (hl.trans h)⟩
  have he := List.inj_on_of_nodup_map (unique_ok g.small) yk xk hr
  exact (ne_of_lt hl) (congrArg rad he)

lemma allowed {v w f : Finset ℕ} (g : Geometry v w f) : f ⊆ Icc 6098602 n := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := g.fromF hd
  have hr := minRad g hx
  obtain ⟨hl,hu⟩ := interiorV g x (g.fromW hx).1
  apply mem_Icc.mpr
  unfold distAt skip n
  unfold rad at *
  split <;> omega

/-- A nonzero shift is used on the right at the four possible collisions
   of distances to the fixed endpoints. -/
lemma moved {x : ℕ} (hx : skip x ≠ 0) :
    x ∈ [15708537,14670873,15760333,14571951] ∧ 14571951 ≤ x ∧ skip x = 18 := by
  unfold skip at hx ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  split at hx <;> split <;> omega

lemma atRadius {v w f : Finset ℕ} (g : Geometry v w f) {x y : ℕ} (hx : x ∈ v) (hy : y ∈ v)
    (hp : rad y < rad x ∨ rad y = rad x ∧ y ≤ x) (hd : distAt x ≤ rad y) :
    y = x ∨ (x+y = 23999944 ∧ 14571951 ≤ x ∧ skip x = 18) := by
  have eq : rad y = rad x := by
    rcases hp with lt | h
    · by_cases hn : skip x = 0
      · rw [distAt,hn,Nat.sub_zero] at hd
        exact (lt.not_ge hd).elim
      obtain ⟨h,-,hs⟩ := moved hn
      have ha := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp g.clear x h) y ((g.listed y).mp hy))
      rw [distAt,hs] at hd
      omega
    · exact h.1
  have le := (hp.resolve_left (not_lt_of_ge eq.ge)).2
  by_cases hn : skip x = 0
  · have hny : skip y = 0 := by
      by_contra h
      have h0 := (moved h).2.1
      unfold rad at eq
      have he : x = y := by omega
      exact h (he ▸ hn)
    refine Or.inl (List.inj_on_of_nodup_map (unique_ok g.apart) ?_ ?_ eq)
    · exact List.mem_filter.mpr ⟨(g.listed y).mp hy, decide_eq_true hny⟩
    · exact List.mem_filter.mpr ⟨(g.listed x).mp hx, decide_eq_true hn⟩
  obtain ⟨-,hg,hs⟩ := moved hn
  unfold rad at eq
  omega

end Geometry

end JG8
end

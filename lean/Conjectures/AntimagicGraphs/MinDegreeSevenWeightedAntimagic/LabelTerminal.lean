import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Star

/-! Assigning terminal labels. The optional exceptional pair is handled by
a correction to centers in one residue class before applying star ordering. -/
namespace WAM.Label

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma res_three (a b : ℤ) : ((a + 3*b : ℤ) : ZMod 3) = a := by
  push_cast
  simp [show (3 : ZMod 3) = 0 by decide]

lemma res_eq {a b c d : ℤ} (h : a + 3*b = c + 3*d) : (a : ZMod 3) = (c : ZMod 3) := by
  rw [← res_three a b, h, res_three]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma correction (m : X → Y) (p : Option X) (a : X → ℤ) (b : Y → ℤ)
    (he : ∀ x, p = some x → (a x : ZMod 3) ≠ (b (m x) : ZMod 3)) :
    ∃ c : X → ℤ, (p = none → ∀ x, c x = 0) ∧
      (∀ x z, (a x : ZMod 3) = (a z : ZMod 3) → c x = c z) ∧
      ∀ z, p = some z → ∀ x, (a x : ZMod 3) = (b (m z) : ZMod 3) →
        c x + b (m z) = c z + a z := by
  cases p with
  | none => exact ⟨fun _ => 0, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩
  | some z =>
    let c : X → ℤ := fun x =>
      if (a x : ZMod 3) = (b (m z) : ZMod 3) then a z - b (m z) else 0
    refine ⟨c, by simp, ?_, ?_⟩
    · intro x y h
      simp only [c, h]
    · intro y hy x hx
      obtain rfl := Option.some.inj hy
      simp [c, hx, he _ rfl]

omit [Fintype X] [DecidableEq Y] in
lemma one_terminal (f : Y → X) (m : X → Y) (hf : ∀ x, f (m x) = x)
    (hm : Function.Surjective m) (k : Y → ℕ) (z : X) :
    (∑ y with f y = z, (k y : ℤ)) = (k (m z) : ℤ) := by
  apply Finset.sum_eq_single_of_mem (m z) (by simp [hf])
  intro y hy hne
  obtain ⟨x, rfl⟩ := hm y
  have hx : x = z := by simpa [hf] using (Finset.mem_filter.mp hy).2
  exact (hne (congrArg m hx)).elim

theorem terminal (f : Y → X) (m : X → Y) (hf : ∀ x, f (m x) = x)
    (p : Option X) (hp : p ≠ none → Function.Surjective m) (a : X → ℤ) (b : Y → ℤ)
    (ha : ∀ x, (a x : ZMod 3) ≠ 0)
    (hb : ∀ x, p ≠ some x → (b (m x) : ZMod 3) = 0)
    (he : ∀ x, p = some x → (a x : ZMod 3) ≠ (b (m x) : ZMod 3)) :
    ∃ k : Y → ℕ, Set.BijOn k Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      (Function.Injective fun x => a x + 3 * (∑ y with f y = x, (k y : ℤ))) ∧
      ∀ x y, a x + 3 * (∑ z with f z = x, (k z : ℤ)) ≠ b y + 3 * (k y : ℤ) := by
  obtain ⟨c, hc0, heq, hc⟩ := correction m p a b he
  obtain ⟨k, hk, hi, hxy⟩ := star_order f m hf (fun x => (a x + c x) / 3) (fun y => b y / 3)
  let r : X → ℤ := fun x => ∑ y with f y = x, (k y : ℤ)
  have hadj : Function.Injective (fun x => a x + c x + 3 * r x) := by
    intro x z hx
    apply hi
    change a x + c x + 3 * r x = a z + c z + 3 * r z at hx
    change (a x + c x) / 3 + r x = (a z + c z) / 3 + r z
    omega
  refine ⟨k, hk, ?_, ?_⟩
  · intro x z hx
    change a x + 3 * r x = a z + 3 * r z at hx
    have hcz := heq x z (res_eq hx)
    apply hadj
    dsimp only
    omega
  · intro x y h
    change a x + 3 * r x = b y + 3 * (k y : ℤ) at h
    by_cases hy : y ∈ Set.range m
    · obtain ⟨z, rfl⟩ := hy
      by_cases hz : p = some z
      · have hr : r z = (k (m z) : ℤ) :=
          one_terminal f m hf (hp (by rw [hz]; simp)) k z
        have hres := res_eq h
        have had := hc z hz x hres
        have hxz : x = z := by
          apply hadj
          dsimp only
          omega
        subst x
        exact he z hz hres
      · exact ha x ((res_eq h).trans (hb z hz))
    · have hnone : p = none := by
        by_contra hh
        exact hy (hp hh y)
      have hc' := hc0 hnone x
      apply hxy x y hy
      change (a x + c x) / 3 + r x = b y / 3 + (k y : ℤ)
      omega

end WAM.Label

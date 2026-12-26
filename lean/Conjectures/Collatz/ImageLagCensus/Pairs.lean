import Conjectures.Collatz.ImageLagCensus.Base

namespace CollatzCensus

/- Two consecutive inputs 8l+4 and 8l+5 agree after three steps.
The parity of their common value records whether one extra step is needed. -/
private def target (z : ℕ) : ℕ := if z % 3 = 2 then z else 2*z

def seed (z : ℕ) : ℕ := 8 * (target z / 3) + 4

private theorem merge (l : ℕ) :
    V 3 (8*l+4) = 3*l+2 ∧ V 3 (8*l+4+1) = 3*l+2 := by
  change T (T (T (8*l+4))) = _ ∧ T (T (T (8*l+4+1))) = _
  have h1 : T (8*l+4) = 4*l+2 := by unfold T; split <;> omega
  have h2 : T (4*l+2) = 2*l+1 := by unfold T; split <;> omega
  have h3 : T (2*l+1) = 3*l+2 := by unfold T; split <;> omega
  have h4 : T (8*l+4+1) = 12*l+8 := by unfold T; split <;> omega
  have h5 : T (12*l+8) = 6*l+4 := by unfold T; split <;> omega
  have h6 : T (6*l+4) = 3*l+2 := by unfold T; split <;> omega
  rw [h1,h2,h3,h4,h5,h6]
  exact ⟨rfl,rfl⟩

theorem seed_bounds {z : ℕ} (hz : z % 2 = 1) : 1 ≤ seed z ∧ seed z ≤ 12*z := by
  unfold seed target
  split <;> omega

theorem seed_inj {z w : ℕ} (hz : z % 2 = 1) (hw : w % 2 = 1) (he : seed z = seed w) : z = w := by
  unfold seed target at he
  split at he <;> split at he <;> omega

theorem seed_steps {z : ℕ} (hu : z % 3 ≠ 0) :
    ∃ j ≤ 4, V j (seed z) = z ∧ V j (seed z + 1) = z := by
  obtain ⟨h,k⟩ := merge (target z / 3)
  have ht : 3 * (target z / 3) + 2 = target z := by unfold target; split <;> omega
  rw [ht] at h k
  change V 3 (seed z) = target z at h
  change V 3 (seed z + 1) = target z at k
  by_cases hz : z % 3 = 2
  · rw [target, ite_eq_left hz] at h k
    exact ⟨3, by decide, h, k⟩
  · have ht' : T (target z) = z := by rw [target, ite_eq_right hz, T]; split <;> omega
    refine ⟨3+1, by decide, ?_, ?_⟩
    · rw [v_succ, h, ht']
    · rw [v_succ, k, ht']

/- After moving far enough forward along a periodic orbit a new period
cannot appear. Advancing by a multiple of p returns to the starting value. -/
theorem cycle_late {p y D : ℕ} (hp : 0 < p) (hc : V p y = y)
    (hd : V D y ≠ y) (n : ℕ) :
    V p (V n y) = V n y ∧ V D (V n y) ≠ V n y := by
  constructor
  · rw [← v_add, v_add', hc]
  intro h
  have hn : n ≤ n*p := Nat.le_mul_of_pos_right n hp
  have hh : V (n*p - n) (V n y) = y := by
    rw [← v_add, Nat.sub_add_cancel hn, v_mul hc]
  apply hd
  have h' := congrArg (V (n*p - n)) h
  rw [← v_add (n*p - n) D, v_add' (n*p - n) D, hh] at h'
  exact h'

end CollatzCensus

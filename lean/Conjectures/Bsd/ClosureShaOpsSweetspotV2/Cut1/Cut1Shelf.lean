import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale

/- Adapted from openai/math, OAI.NumberTheory.RankCircuits.NSA.{Shelf,Hull}
   at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter

namespace Plane

theorem trim_prefix (s : Stage) (i : Sample) :
    (trim s i).tape.flatten <+: i.tape.flatten :=
  (List.take_prefix _ _).flatten

private theorem tapeAux_length {a b c l} (n : ℕ) :
    (tapeAux a b c l n).length = n := by
  induction n <;> simp [tapeAux, *]

private theorem tapeAux_flat {a b c l} (n : ℕ) :
    (tapeAux a b c l n).flatten.length = n * l.length := by
  induction n with
  | zero => simp [tapeAux]
  | succ n ih =>
    simp only [tapeAux, List.flatten_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem tapeAux_take {a b c l} {n m : ℕ} (h : m ≤ n) :
    (tapeAux a b c l n).take m = tapeAux a b c l m := by
  induction n, h using Nat.le_induction with
  | base => simp [List.take_of_length_le, tapeAux_length]
  | succ n h ih =>
    rw [tapeAux, List.take_append_of_le_length (by simpa [tapeAux_length]), ih]

private theorem often {P : Sample → Prop} (y : Input)
    (h : ∀ x, y ≤ x → P (sample x)) : ∀ᶠ i in full, P i := by
  classical
  exact ((eventually_ge_atTop y).mono h).filter_mono (Ultrafilter.of_le _)

theorem short : ∀ᶠ i in full, i.tape.flatten.length ≤ i.budget :=
  often (0,id,∅,id) fun _ _ => by
    simp only [sample, tapeAux_flat]
    exact le_max_right ..

def Stage.next (s : Stage) : Stage := fun n => s.at n + 1

theorem capture (s : Stage) (f : Sample → Scroll) :
    ∀ᶠ i in full, f (trim s i) ∈ (trim s.next i).tape.flatten := by
  refine often (0,s.next.at,{f},id) fun x h => ?_
  have hm : s.at x.1 + 1 ≤ x.2.1 x.1 := h.2.1 x.1
  have hf : f ∈ x.2.2.1.toList :=
    Finset.mem_toList.mpr (h.2.2.1 (Finset.mem_singleton_self _))
  have nx : s.next.at x.1 = s.at x.1 + 1 := rfl
  simp only [sample, trim, nx, tapeAux_take hm, tapeAux_take (Nat.le_of_succ_le hm)]
  rw [tapeAux, List.flatten_append, List.flatten_singleton]
  exact List.mem_append_right _ (List.mem_map_of_mem hf)

namespace Stage

theorem total (s t : Stage) : s ≤ t ∨ t ≤ s :=
  Ultrafilter.eventually_or.mp (Filter.Eventually.of_forall fun _ => le_total _ _)

theorem le_next (s : Stage) : s ≤ s.next :=
  Filter.Eventually.of_forall fun _ => Nat.le_succ _

theorem first_le (s : Stage) : first ≤ s :=
  Filter.Eventually.of_forall fun _ => Nat.zero_le _

def joint (s t : Stage) : Stage := fun n => max (s.at n) (t.at n)

theorem le_joint_left (s t : Stage) : s ≤ s.joint t :=
  Filter.Eventually.of_forall fun _ => le_max_left ..

theorem le_joint_right (s t : Stage) : t ≤ s.joint t :=
  Filter.Eventually.of_forall fun _ => le_max_right ..

end Stage
end Plane

instance orderOfSource {K : Type} (x : Source K) : LinearOrder x.Coord := x.order
instance nonemptyOfSource {K : Type} (x : Source K) : Nonempty x.Coord := x.nonempty

theorem trim_congr (j : Stage) (s) (a b : Outer) (e : ∀ i ≤ j.coord, a i = b i) :
    trim j ⟨s,a⟩ = trim j ⟨s,b⟩ := by unfold trim; rw [j.depends s a b e]

namespace Stage

theorem small (j : Stage) :
    ∀ᶠ w in full, j.z w < max w.idx (horizonCount w.idx) := by
  filter_upwards [plane (Plane.budget_ge j.exponent), idx_ge id] with w h k
  exact (j.size w).trans_le ((Nat.pow_le_pow_right (rootCount_pos _) (h.trans (k.trans
    (Nat.le_succ _)))).trans (root_pow _))

end Stage
end Conjectures.Bsd.ShaAvArenaV2.ShelfModel

import Conjectures.TriangleLogSaving.Gv01.VOps

namespace GV01

theorem answers_sound {a b i n z : ℕ} (h : (answers a b n z).testBit i = true) :
    inspectOne a b i = true := by
  induction n generalizing z with
  | zero => simp [answers] at h
  | succ n ih =>
    rw [answers] at h
    cases e : inspectOne a b (z % 16384) with
    | false =>
      change (cond (inspectOne a b (z % 16384)) _ 0 : ℕ).testBit i = true at h
      simp [e] at h
    | true =>
      change (cond (inspectOne a b (z % 16384))
        ((1 <<< (z % 16384)) ||| answers a b n (z >>> 14)) 0).testBit i = true at h
      rw [e,Bool.cond_true,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact h ▸ e
      · exact ih h

def Block := ℕ × ℕ × ℕ

def ValidBlock (s : Block) : Prop :=
  ∀ i, s.2.2.testBit i = true → inspectOne s.1 s.2.1 i = true

def GoodBlocks (l : List Block) : Prop := ∀ s ∈ l, ValidBlock s

lemma checked {u v w : ℕ} (n z : ℕ) (h : answers u v n z = w) :
    ValidBlock (u,v,w) := by
  subst w
  exact fun _ h' => answers_sound h'

lemma nil_good : GoodBlocks [] := by simp [GoodBlocks]
lemma cons_good {s : Block} {l : List Block} (hs : ValidBlock s) (hl : GoodBlocks l) :
    GoodBlocks (s::l) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hs
  · exact hl r hr
lemma append_good {a b : List Block} (ha : GoodBlocks a) (hb : GoodBlocks b) :
    GoodBlocks (a ++ b) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

end GV01

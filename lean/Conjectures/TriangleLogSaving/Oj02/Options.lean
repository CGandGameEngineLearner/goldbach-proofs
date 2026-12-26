import Conjectures.TriangleLogSaving.Oj02.OptCert
import Conjectures.TriangleLogSaving.Oj02.OptScreen
import Conjectures.TriangleLogSaving.Oj02.OptShape

namespace OJ
open Finset Opt Verify
open scoped Classical

private def encodeOpt : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| encodeOpt xs

private theorem encodeOpt_spec (l : List ℕ) (x : ℕ) :
    (encodeOpt l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [encodeOpt]
  | cons y ys ih =>
    rw [encodeOpt, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := y) (b := x)]

theorem options (i : ℕ) (hi : i ∈ G) (t : Finset ℕ) :
    (t ⊆ X ∧ t.card = 3 ∧ ok (src i ∪ t)) ↔ t ∈ (choices i).map bitsView := by
  constructor
  · rintro ⟨hs,hc,hok⟩
    obtain ⟨x,hx,y,hy,hxy,z,hz,hyz,rfl⟩ := as_pack hs hc
    refine List.mem_map.mpr ⟨pack x y z, ?_, rfl⟩
    rw [← base_choices i]
    apply screen _ (base_mem i) x hx y hy hxy z hz hyz
    apply List.all_eq_true.mpr
    intro w hw
    have hW := test_law hw
    have hdot := (dot_spec (filter_subset _ _) (triple_spec hi hs) (view_eq w)).mpr
      (hok _ hW)
    rw [reduce_slot hW (view_eq w) hi] at hdot
    rw [Bool.not_eq_true', fast_eq, hdot]
  · intro hm
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    obtain ⟨_,hs,hc⟩ := (shape i).2 n hn
    refine ⟨hs,hc,?_⟩
    intro W hW
    have hw : ∀ x ∈ D, (encodeOpt W.toList).testBit x = true ↔ x ∈ W := by
      intro x _
      rw [encodeOpt_spec, mem_toList]
    apply (dot_spec (mem_powerset.mp (mem_filter.mp hW).1) (triple_spec hi hs) hw).mp
    rw [reduce_slot hW hw hi]
    exact reference hW hw (base_mem i) ((base_choices i).symm ▸ hn)

theorem choices_nodup (i : ℕ) (_hi : i ∈ G) :
    ((choices i).map bitsView).Nodup :=
  Opt.distinct i

end OJ

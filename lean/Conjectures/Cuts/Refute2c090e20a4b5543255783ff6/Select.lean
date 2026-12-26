import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Gather
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Book
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Flags

/- Combine the independently checked parent partitions under a common
edit budget. A combination is retained only when every conditional
separation requirement is met. Membership in the final list is checked
on the complete bitset of row indices. -/
open Finset OA09Fix
namespace OA09Search

def sums : List (List Out) → ℕ → List Out
  | [], _ => [(0,0,0)]
  | L :: ls, b =>
    L.flatMap fun u =>
      if u.1 ≤ b then (sums ls (b-u.1)).map (merge u) else []

def known (v : Out) : Bool :=
  !OA09Flags.passes v.2.1 || (List.range 736).any (fun k => target k == v.2.2)

def inspect (rest : List (List Out)) (u : Out) : Bool :=
  (sums rest (6 - u.1)).all (fun v => known (merge u v))

theorem sums_mem (f : ℕ → Out) (ls : ℕ → List Out)
    {ps : List ℕ} (hf : ∀ p ∈ ps, f p ∈ ls p) {b : ℕ} (hb : (collect ps f).1 ≤ b) :
    collect ps f ∈ sums (ps.map ls) b := by
  induction ps generalizing b with
  | nil => exact List.mem_singleton_self _
  | cons p ps ih =>
    change (f p).1 + (collect ps f).1 ≤ b at hb
    rw [List.map_cons, sums]
    refine List.mem_flatMap.mpr ⟨f p,hf _ List.mem_cons_self,?_⟩
    rw [ite_eq_left (by omega : (f p).1 ≤ b)]
    exact List.mem_map.mpr ⟨_,ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (by omega),rfl⟩

theorem found {v : Out} (h : known v = true) (hp : OA09Flags.passes v.2.1 = true) :
    ∃ k < 736, target k = v.2.2 := by
  simpa [known, hp, List.any_eq_true] using h

theorem inspect_ok (f : ℕ → Out) (ls : ℕ → List Out) (p : ℕ) (ps : List ℕ)
    (hf : ∀ i ∈ p :: ps, f i ∈ ls i)
    (hb : (collect (p :: ps) f).1 ≤ 6)
    (hp : OA09Flags.passes (collect (p :: ps) f).2.1 = true)
    (hx : (ls p).all (inspect (ps.map ls)) = true) :
    ∃ k < 736, target k = (collect (p :: ps) f).2.2 := by
  apply found _ hp
  have h := List.all_eq_true.mp hx (f p) (hf _ List.mem_cons_self)
  unfold inspect at h
  have h' : (f p).1 + (collect ps f).1 ≤ 6 := hb
  exact List.all_eq_true.mp h _ (sums_mem f ls
    (fun q hq => hf q (List.mem_cons_of_mem p hq)) (by omega))

end OA09Search

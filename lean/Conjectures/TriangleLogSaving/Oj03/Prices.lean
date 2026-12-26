import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Ch
import Conjectures.TriangleLogSaving.Oj03.Data
import Conjectures.TriangleLogSaving.Oj03.Laws

namespace J
open Finset
open scoped Classical

def deny : List (ℕ × ℕ) := [(30, 9), (30, 45), (30, 51), (30, 67), (30, 96), (30, 124), (37, 40), (37, 44), (37, 51), (37, 77), (37, 78), (37, 124), (37, 154), (37, 170), (47, 44), (47, 77), (47, 78), (47, 79), (47, 95), (47, 105), (103, 10), (103, 34), (103, 67), (103, 78), (103, 112), (103, 154), (121, 34), (121, 61), (121, 67), (121, 95), (173, 7), (173, 9), (173, 10), (173, 40), (173, 51), (173, 77), (173, 112)]
def steps (k n : ℕ) := (List.range k).map fun j => (n >>> (28*j)) % 2^28

def audit (i : ℕ) : (List ℕ × ℕ × ℕ) → Bool
  | ([x,y,z], k, v) =>
    let q := [x,y,z]
    let c := total i q.toFinset
    chargeOK i x y z (steps k v) &&
    decide (c ≤ 32*k + off i) &&
    (decide (c + 10 < 32*k + off i) || (thin i).contains q)
  | _ => false

def sheet (i : ℕ) (book : List (List ℕ × ℕ × ℕ)) : Bool :=
  book.all (audit i) && (cand i).all fun q =>
    (q.any fun x => deny.contains (i,x)) || book.any fun a => a.1 == q

theorem audit_price (f : ℕ → Finset ℕ) {i : ℕ} (hi : i ∈ G)
    (u : List ℕ × ℕ × ℕ) (ha : audit i u = true) (he : f i = u.1.toFinset) :
    priced f i := by
  match u with
  | ([x,y,z],k,v) =>
    simp only [audit, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at ha
    change f i = [x,y,z].toFinset at he
    have hf : f i = {x,y,z} := by simpa using he
    have hh := charge hi hf ha.1.1
    have hlen : k ≤ tally f i := by simpa only [steps, List.length_map, List.length_range, tally] using hh
    unfold priced
    rw [he]
    obtain ⟨⟨_,low⟩,ho⟩ := ha
    constructor
    · omega
    · intro up
      rcases ho with h | h
      · omega
      · exact ⟨[x,y,z],h,rfl⟩
  | ([],_,_) | ([_],_,_) | ([_,_],_,_) | (_::_::_::_::_,_,_) => simp [audit] at ha

theorem sheet_price {i : ℕ} {book : List (List ℕ × ℕ × ℕ)}
    (h : sheet i book = true) (f : ℕ → Finset ℕ) (hf : valid f) (hi : i ∈ G)
    (hb : ∀ x, (i,x) ∈ deny → x ∉ f i) : priced f i := by
  obtain ⟨q,hq,he⟩ := valid_cand f hf i hi
  simp only [sheet, Bool.and_eq_true] at h
  have hu := h
  have test := List.all_eq_true.mp hu.2 q hq
  simp only [Bool.or_eq_true] at test
  rcases test with hn|hy
  · obtain ⟨x,hx,hm⟩ := List.any_eq_true.mp hn
    exact (hb x (List.contains_iff_mem.mp hm) (by rw [he]; exact List.mem_toFinset.mpr hx)).elim
  · obtain ⟨u,hu',hue⟩ := List.any_eq_true.mp hy
    exact audit_price f hi u (List.all_eq_true.mp hu.1 u hu') (by rw [beq_iff_eq.mp hue,he])

end J

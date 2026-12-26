import Conjectures.TriangleLogSaving.Ok04.Grid
import Conjectures.TriangleLogSaving.Ok04.Bounds

/-!
We use the five dual coordinates from carl-joseph-lee's OH05.
For fixed a,b,c the determinant is bilinear in the two erased rows.
Evaluating the first variable at stride 176 and the second at stride
one packs all ordered erasure pairs in one signed integer.
-/

namespace Summit.OK4
open Finset Summit.Gale

private theorem weighted (f : V → ℤ)
    (add : ∀ u v : V, ∀ k : ℤ, f
      ⟨u.u0+k*v.u0,u.u1+k*v.u1,u.u2+k*v.u2,u.u3+k*v.u3,u.u4+k*v.u4⟩ = f u + k * f v)
    (s : ℕ) (L : List V) :
    f (space (2^s) L) =
      ∑ j ∈ range L.length, f (L.getD j zeroV) * (2:ℤ)^(s*j) := by
  induction L with
  | nil =>
    have h := add zeroV zeroV 1
    have h0 : f zeroV = 0 := by
      simp only [zeroV, mul_zero,add_zero,one_mul] at h ⊢
      omega
    simp [space,h0]
  | cons u us ih =>
    rw [space]
    rw [add,ih,List.length_cons,sum_range_succ',mul_sum]
    simp only [List.getD_cons_succ,List.getD_cons_zero,mul_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_succ,pow_add]
    ring

private theorem vectors_length : vectors.length = 176 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem packed_space : packed = space (2^64) vectors := by
  have h : ∀ i : Fin 5, packed.get i = (space (2^64) vectors).get i := by decide +kernel
  suffices ∀ u v : V, (∀ i : Fin 5, u.get i = v.get i) → u = v from this _ _ h
  rintro ⟨a,b,c,d,e⟩ ⟨p,q,r,s,t⟩ hv
  have ap : a = p := hv 0
  have bq : b = q := hv 1
  have cr : c = r := hv 2
  have ds : d = s := hv 3
  have et : e = t := hv 4
  rw [ap,bq,cr,ds,et]

private theorem fit_rows (v : V) :
    dot v packed = ∑ j ∈ range 176, dot v (g j) * (2:ℤ)^(64*j) := by
  have h := weighted (dot v) (by intros; unfold dot; dsimp only; ring) 64 vectors
  rw [vectors_length] at h
  rw [packed_space]
  exact h

private theorem split_grid (f : ℕ → ℤ) (n : ℕ) :
    ∑ z ∈ range (n*176), f z =
      ∑ x ∈ range n, ∑ y ∈ range 176, f (176*x+y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ n,mul_comm n 176]

def entry (a b c n : ℕ) : ℤ :=
  dot (normal (g a) (g b) (g c) (g (n/176))) (g (n % 176))

lemma read_entry (a b c x y : ℕ) (hy : y < 176) :
    entry a b c (176*x+y) = dot (normal (g a) (g b) (g c) (g x)) (g y) := by
  rw [entry,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hy,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hy]

theorem packed_grid (a b c : ℕ) :
    dot (normal (g a) (g b) (g c) giant) packed =
      ∑ n ∈ range (176*176), entry a b c n * (2:ℤ)^(64*n) := by
  have h := weighted (fun u => dot (normal (g a) (g b) (g c) u) packed)
    (fun u v k => det_add _ _ _ u v _ k) (64*176) vectors
  rw [vectors_length] at h
  rw [giant,h,split_grid]
  refine sum_congr rfl fun x _ => ?_
  rw [fit_rows,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [read_entry _ _ _ _ _ (mem_range.mp hy)]
  unfold g
  rw [mul_assoc,← pow_add, show 64*y + 64*176*x = 64*(176*x+y) by ring]

end Summit.OK4

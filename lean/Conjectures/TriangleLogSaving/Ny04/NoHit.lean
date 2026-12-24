import Conjectures.TriangleLogSaving.Ny04.Graph
import Conjectures.TriangleLogSaving.Ny04.Positive
import Conjectures.TriangleLogSaving.Ny04.Report

namespace XFour
open Finset
namespace Obstruction

lemma cover (T : Finset ℕ) (sub : T ⊆ I)
    (near : ∀ i ∈ T, ∀ j ∈ T, i < j →
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i) : Extension.Covered T := by
  by_cases ne : T.Nonempty
  · exact extend sub ne near
  · have atZero : ({0} : Finset ℕ) ⊆ I := singleton_subset_iff.mpr
      (mem_range.mpr (by decide : 0 < 179))
    have vac : ∀ i ∈ ({0} : Finset ℕ), ∀ j ∈ ({0} : Finset ℕ), i < j →
        ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
      intro i hi j hj lt
      rw [mem_singleton.mp hi,mem_singleton.mp hj] at lt
      exact False.elim (lt_irrefl _ lt)
    obtain ⟨i,hi,j,ij,k,ik,lt,lt',hj,hk,_⟩ := extend atZero (singleton_nonempty _) vac
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨i,hi,j,ij,k,ik,lt,lt',hj,hk,empty_subset _⟩

lemma addEntry (U : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) :
    ∑ x ∈ insert p U, f x = (∑ x ∈ U, f x) + if p ∈ U then 0 else f p := by
  by_cases h : p ∈ U
  · rw [insert_eq_of_mem h, ite_eq_left h, add_zero]
  · rw [sum_insert h, ite_eq_right h, add_comm]

/- An erased row that also belongs to the triangle is already counted.
   Its additional coefficient must be set to zero. -/
lemma five (a s : ℕ → ℝ) {p q i j k : ℕ}
    (hp : p ∈ I) (hq : q ∈ I) (pq : p < q)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ij : i < j) (jk : j < k)
    (hs : ∀ t ∈ I \ {p,q}, s t ≠ 0 → t ∈ ({i,j,k} : Finset ℕ))
    (h : ∑ t ∈ I, a t * s t = 0) :
    s i * a i + s j * a j + s k * a k +
      (if p ∈ ({i,j,k} : Finset ℕ) then 0 else s p) * a p +
      (if q ∈ ({i,j,k} : Finset ℕ) then 0 else s q) * a q = 0 := by
  have sub : ({q,p,i,j,k} : Finset ℕ) ⊆ I :=
    insert_subset hq (insert_subset hp (insert_subset hi
      (insert_subset hj (singleton_subset_iff.mpr hk))))
  rw [← sum_subset sub] at h
  · have nq : q ∈ ({p,i,j,k} : Finset ℕ) ↔ q ∈ ({i,j,k} : Finset ℕ) := by
      rw [mem_insert,or_iff_right pq.ne.symm]
    rw [addEntry,addEntry] at h
    simp only [nq] at h
    rw [sum_insert (by simp [ij.ne,(ij.trans jk).ne]), sum_insert (by simp [jk.ne]),
        sum_singleton] at h
    by_cases h1 : p ∈ ({i,j,k} : Finset ℕ) <;>
      by_cases h2 : q ∈ ({i,j,k} : Finset ℕ) <;>
      simp only [h1,h2,ite_true,ite_false,zero_mul] at h ⊢ <;> linarith only [h]
  · intro t ht out
    rw [mem_insert,mem_insert,not_or,not_or] at out
    have ext : t ∈ I \ {p,q} := mem_sdiff.mpr ⟨ht,fun he => by
      rw [mem_insert,mem_singleton] at he
      exact (not_or.mpr ⟨out.2.1,out.1⟩) he⟩
    have hz : s t = 0 := by_contra (fun hne => out.2.2 (hs t ext hne))
    rw [hz,mul_zero]

end Obstruction

lemma nohit
    (proj : ∀ i j k : ℕ, Tri i j k → ∀ x y : ℕ, x ∈ I → y ∈ I → x < y →
      goodPair x y → ∀ a b c d e : ℝ, (∀ t : Fin 8,
        a * (adj (171+t.val) i : ℝ) + b * (adj (171+t.val) j : ℝ) +
        c * (adj (171+t.val) k : ℝ) + d * (adj (171+t.val) x : ℝ) +
        e * (adj (171+t.val) y : ℝ) = 0) →
      (x ∉ ({i,j,k} : Finset ℕ) → d = 0) ∧ (y ∉ ({i,j,k} : Finset ℕ) → e = 0))
    (ind : ∀ i j k : ℕ, Tri i j k → ∀ a b c : ℝ, (∀ t : Fin 8,
        a * (adj (171+t.val) i : ℝ) + b * (adj (171+t.val) j : ℝ) +
        c * (adj (171+t.val) k : ℝ) = 0) → a = 0 ∧ b = 0 ∧ c = 0)
    (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) (pq : p < q) (good : goodPair p q)
    (a b : ℕ → ℝ) (h : hit {p,q} a b) : False := by
  classical
  let s (l : ℕ) := sc (a-b) (r l)
  let T := (I \ {p,q}).filter fun l => s l ≠ 0
  have ti : T ⊆ I := fun _ h' => (mem_sdiff.mp (mem_filter.mp h').1).1
  have pos (x : ℕ) (hx : x ∈ D) : 0 < (a+b) x := add_pos (h.1 x hx) (h.2.1 x hx)
  have half (l) (hl : l ∈ T) :
      2 * ∑ x ∈ r l, (a+b) x = ∑ x ∈ D, (a+b) x :=
    middle a b (ti hl) (h.2.2.2 l (mem_filter.mp hl).1) (mem_filter.mp hl).2
  obtain ⟨i,hi,j,ej,k,ek,ij,jk,hj,hk,sub⟩ := Obstruction.cover T ti
    (fun l hl m hm lt => closeRows (a+b) pos (ti hl) (ti hm) lt (half l hl) (half m hm))
  have ht : Tri i j k := ⟨hi,ej,ek⟩
  let U : Finset ℕ := {i,j,k}
  have supp (l) (hl : l ∈ I \ {p,q}) (hne : s l ≠ 0) : l ∈ U :=
    sub (mem_filter.mpr ⟨hl,hne⟩)
  let d := if p ∈ U then 0 else s p
  let e := if q ∈ U then 0 else s q
  have eq (t : Fin 8) :
      s i * (adj (171+t.val) i : ℝ) + s j * (adj (171+t.val) j : ℝ) +
      s k * (adj (171+t.val) k : ℝ) + d * (adj (171+t.val) p : ℝ) +
      e * (adj (171+t.val) q : ℝ) = 0 := by
    have lt : 171+t.val ∈ I := mem_range.mpr (by omega : 171+t.val < 179)
    have out : 171+t.val ∉ D := fun h' => (Nat.not_lt.mpr (Nat.le_add_right _ _)) (mem_range.mp h')
    have z := expand_sum adj ptsOK mat (a-b) _ lt
    rw [ite_eq_right out] at z
    exact Obstruction.five (fun l => (adj (171+t.val) l : ℝ)) s hp hq pq
      hi hj hk ij jk supp z
  obtain ⟨dp,eq'⟩ := proj i j k ht p q hp hq pq good (s i) (s j) (s k) d e eq
  have dz : d = 0 := by
    by_cases inU : p ∈ U
    · exact ite_eq_left inU
    · exact dp inU
  have ez : e = 0 := by
    by_cases inU : q ∈ U
    · exact ite_eq_left inU
    · exact eq' inU
  obtain ⟨zi,zj,zk⟩ := ind i j k ht (s i) (s j) (s k)
    (fun t => by simpa only [dz,ez,zero_mul,add_zero] using eq t)
  apply h.2.2.1
  have vanish (l : ℕ) (hl : l ∈ I) : s l = 0 := by
    by_cases hU : l ∈ U
    · simp only [U,mem_insert,mem_singleton] at hU
      rcases hU with rfl|rfl|rfl
      · exact zi
      · exact zj
      · exact zk
    by_cases ep : l = p
    · subst l
      simpa only [d,ite_eq_right hU] using dz
    by_cases eqp : l = q
    · subst l
      simpa only [e,ite_eq_right hU] using ez
    have outside : l ∈ I \ {p,q} :=
      mem_sdiff.mpr ⟨hl,by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ep,eqp⟩⟩
    exact by_contra fun nz => hU (supp l outside nz)
  intro x hx
  exact sub_eq_zero.mp (inject (a-b) vanish x hx)

end XFour

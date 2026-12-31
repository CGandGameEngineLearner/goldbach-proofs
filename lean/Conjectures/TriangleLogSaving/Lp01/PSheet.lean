import Conjectures.TriangleLogSaving.Lp01.PProducts
import Mathlib.Data.Nat.Factorization.Basic

namespace LP01
open Finset

theorem tally_union {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A) (hd : Disjoint S T)
    (P : ℕ → Prop) [DecidablePred P] :
    ((rows (S ∪ T)).filter P).card = ((rows S).filter P).card + ((rows T).filter P).card := by
  simp only [rows, card_filter, sum_biUnion (col_pair _ (union_subset hs ht)),
    sum_biUnion (col_pair _ hs), sum_biUnion (col_pair _ ht), sum_union hd]

def Sheet (S : Finset ℕ) (count score Q : ℕ) : Prop :=
  S ⊆ A ∧ S.card = count ∧ G S = score ∧ Q ≠ 0 ∧
    ∀ d ∈ Finset.Icc 2 D, ((rows S).filter fun x => d ∣ x).card = Q.factorization d

theorem blank : Sheet ∅ 0 0 1 := by simp [Sheet, G, rows]

theorem unite {S T : Finset ℕ} {ns nt gs gt p q : ℕ}
    (h : Sheet S ns gs p) (k : Sheet T nt gt q) (hd : Disjoint S T) :
    Sheet (S ∪ T) (ns+nt) (gs+gt) (p*q) := by
  obtain ⟨hs,cs,as',ps,ds⟩ := h
  obtain ⟨ht,ct,at',pt,dt⟩ := k
  refine ⟨union_subset hs ht, by rw [card_union_of_disjoint hd, cs, ct], ?_,
    mul_ne_zero ps pt, ?_⟩
  · unfold G at *
    rw [tally_union hs ht hd, as', at']
  · intro d hb
    rw [tally_union hs ht hd, ds d hb, dt d hb, Nat.factorization_mul ps pt, Finsupp.add_apply]

theorem row_count {S : Finset ℕ} (ha : S ⊆ A) : (rows S).card = 3*S.card := by
  have hc (j : ℕ) : (col j).card = 3 := by
    have hi : Set.InjOn (entry j) (↑(range 3) : Set ℕ) := by
      intro x _ y _ h
      unfold entry at h
      exact Nat.mul_left_cancel (show 0 < k by decide) (show k*x = k*y by omega)
    rw [col, card_image_of_injOn hi, card_range]
  simp only [rows, card_biUnion (col_pair _ ha), hc, sum_const, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_comm]

def Layer (l : List ℕ) (n g q : ℕ) : Prop :=
  l.Nodup → Sheet l.toFinset n g q

theorem oneLayer {j q g : ℕ} (hc : ColCert j q g) : Layer [j] 1 g q := by
  intro _
  obtain ⟨ha,hg,hd,hp⟩ := hc
  change Sheet {j} 1 g q
  refine ⟨singleton_subset_iff.mpr ha,card_singleton _,?_,hp,?_⟩
  · simpa [G, rows] using hg
  · simpa [rows] using hd

theorem attach {l r : List ℕ} {n g q n' g' q' : ℕ}
    (hl : Layer l n g q) (hr : Layer r n' g' q') :
    Layer (l ++ r) (n+n') (g+g') (q*q') := by
  intro hn
  obtain ⟨hnl,hnr,hd⟩ := List.nodup_append.mp hn
  rw [List.toFinset_append]
  exact unite (hl hnl) (hr hnr) (disjoint_left.mpr fun x hx hy =>
    hd x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)

theorem sameSheet {S T : Finset ℕ} {n g g' q : ℕ} (hs : Sheet S n g q)
    (ht : Sheet T n g' q) : same S T := by
  intro d hd
  have hb := mem_Icc.mp hd
  by_cases e : d = 1
  · simp only [e, one_dvd, filter_true, row_count hs.1, row_count ht.1, hs.2.1, ht.2.1]
  · have hd' : d ∈ Icc 2 D := mem_Icc.mpr (by omega)
    exact (hs.2.2.2.2 d hd').trans (ht.2.2.2.2 d hd').symm

def rising (a : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.blt a x && rising x xs

theorem rising_chain {a : ℕ} {l : List ℕ} (h : rising a l = true) :
    (a :: l).IsChain (· < ·) := by
  induction l generalizing a with
  | nil => exact .singleton _
  | cons x xs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    exact .cons_cons (Nat.blt_eq.mp hh.1) (ih hh.2)


theorem layer_valid {l : List ℕ} {n g q : ℕ} (e : Layer l n g q)
    (h : rising 0 l = true) : Sheet l.toFinset n g q :=
  e (List.isChain_iff_pairwise.mp (rising_chain h)).nodup.tail

theorem compare_layers {l r : List ℕ} {n a b q d : ℕ}
    (s : Sheet l.toFinset n a q) (t : Sheet r.toFinset n b q) (hb : a = b + d) :
    l.toFinset ⊆ A ∧ r.toFinset ⊆ A ∧ same l.toFinset r.toFinset ∧
      G l.toFinset = G r.toFinset + d :=
  ⟨s.1,t.1,sameSheet s t,by rw [s.2.2.1,t.2.2.1,hb]⟩

end LP01

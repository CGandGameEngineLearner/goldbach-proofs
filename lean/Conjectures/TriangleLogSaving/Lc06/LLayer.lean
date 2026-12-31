import Conjectures.TriangleLogSaving.Lc06.LProducts
import Mathlib.Data.Nat.Factorization.Basic

namespace LC06
open Finset

lemma in_range {j : ℕ} (hj : j ∈ A) : j < k :=
  mem_range.mp (mem_filter.mp hj).1

lemma col_pair (S : Finset ℕ) (hs : S ⊆ A) : (↑S : Set ℕ).PairwiseDisjoint col := by
  intro i hi j hj hn
  apply disjoint_left.mpr
  intro x hix hjx
  obtain ⟨a, -, ha⟩ := mem_image.mp hix
  obtain ⟨b, -, hb⟩ := mem_image.mp hjx
  have h : i+k*a = j+k*b := by unfold entry at ha hb; omega
  apply hn
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (in_range (hs hi)),
    Nat.mod_eq_of_lt (in_range (hs hj))] using congrArg (· % k) h

theorem tally_union {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A) (hd : Disjoint S T)
    (P : ℕ → Prop) [DecidablePred P] :
    ((rows (S ∪ T)).filter P).card = ((rows S).filter P).card + ((rows T).filter P).card := by
  simp only [rows, card_filter, sum_biUnion (col_pair _ (union_subset hs ht)),
    sum_biUnion (col_pair _ hs), sum_biUnion (col_pair _ ht), sum_union hd]

def Sheet (S : Finset ℕ) (count score marks Q : ℕ) : Prop :=
  S ⊆ A ∧ S.card = count ∧ G S = score ∧ H S = marks ∧ Q ≠ 0 ∧
    ∀ d ∈ Finset.Icc 2 D, ((rows S).filter fun x => d ∣ x).card = Q.factorization d

theorem blank : Sheet ∅ 0 0 0 1 := by simp [Sheet, G, H, rows]

theorem unite {S T : Finset ℕ} {ns nt gs gt ws wt p q : ℕ}
    (h : Sheet S ns gs ws p) (k : Sheet T nt gt wt q) (hd : Disjoint S T) :
    Sheet (S ∪ T) (ns+nt) (gs+gt) (ws+wt) (p*q) := by
  obtain ⟨hs,cs,as',bs',ps,ds⟩ := h
  obtain ⟨ht,ct,at',bt',pt,dt⟩ := k
  refine ⟨union_subset hs ht, by rw [card_union_of_disjoint hd, cs, ct], ?_, ?_,
    mul_ne_zero ps pt, ?_⟩
  · unfold G at *
    rw [tally_union hs ht hd, as', at']
  · unfold H at *
    rw [tally_union hs ht hd, bs', bt']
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


def Layer (l : List ℕ) (n g h q : ℕ) : Prop :=
  l.Nodup → Sheet l.toFinset n g h q

theorem oneLayer {j q g h : ℕ} (hc : ColCert j q g h) : Layer [j] 1 g h q := by
  intro _
  obtain ⟨ha,hg,hh,hd,hp⟩ := hc
  change Sheet {j} 1 g h q
  refine ⟨singleton_subset_iff.mpr ha,card_singleton _,?_,?_,hp,?_⟩
  · simpa [G, rows] using hg
  · simpa [H, rows] using hh
  · simpa [rows] using hd

theorem attach {l r : List ℕ} {n g h q n' g' h' q' : ℕ}
    (hl : Layer l n g h q) (hr : Layer r n' g' h' q') :
    Layer (l ++ r) (n+n') (g+g') (h+h') (q*q') := by
  intro hn
  obtain ⟨hnl,hnr,hd⟩ := List.nodup_append.mp hn
  rw [List.toFinset_append]
  exact unite (hl hnl) (hr hnr) (disjoint_left.mpr fun x hx hy =>
    hd x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)

theorem sameSheet {S T : Finset ℕ} {n g h g' h' q : ℕ} (hs : Sheet S n g h q)
    (ht : Sheet T n g' h' q) : same S T := by
  intro d hd
  have hb := mem_Icc.mp hd
  by_cases e : d = 1
  · simp only [e, one_dvd, filter_true, row_count hs.1, row_count ht.1, hs.2.1, ht.2.1]
  · have hd' : d ∈ Icc 2 D := mem_Icc.mpr (by omega)
    exact (hs.2.2.2.2.2 d hd').trans (ht.2.2.2.2.2 d hd').symm

theorem chooseLayer {hi lo : List ℕ} {n g h q : ℕ} (i : Fin 5) (b : Finset (Fin 5))
    (x : Layer hi n (g+1) h q) (y : Layer lo n g h q) :
    Layer (if i ∈ b then hi else lo) n (g+(if i ∈ b then 1 else 0)) h q := by
  split
  · exact x
  · exact y

end LC06

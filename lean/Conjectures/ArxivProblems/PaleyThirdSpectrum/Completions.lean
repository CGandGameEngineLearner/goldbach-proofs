import Mathlib
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Agreement
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Reduction

/-!
# Construction and exhaustion

All allowed parameters occur. Determine the possible conjugates and
keep the two top levels separate from the whole quarter-size band.
-/

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

variable (D : Plane T q w)
include D

lemma cross_flip : IsSquare (u-v^q) ↔ IsSquare (v-u^q) := by
  rw [← bar_sq D (x:=u-v^q),D.sub,D.period,mirror_sq D]

lemma admission (a : Pair q u v) (ha : IsSquare (v-u)) (hz : z ∈ ({u,v} : Finset K)) :
    (∀ x ∈ ({u,v} : Finset K), IsSquare (x-z^q)) ↔
      q % 4 = 3 ∧ (coord q u v*(coord q u v)^q)^w = 1 := by
  rw [cross_sign D a ha]
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · simp [opposite_sq D a.left]
  · simp [opposite_sq D a.right,cross_flip D (u:=u) (v:=z),and_comm]

lemma size_pair (hS : Full S) (a : Pair q u v) (sub : ({u,v} : Finset K) ⊆ S)
    (cov : S \ T ⊆ sat q {u,v}) :
    S.card = param q w (coord q u v*(coord q u v)^q) := by
  have ha := hS.clique v (sub (by simp)) u (sub (by simp))
  rw [size_completed D hS (a.reps D) sub cov _ (fun _ hu => admission D a ha hu),
    card_pair a.diff.symm,param,hits_count D a ha]
  split <;> omega

lemma size_singleton (hS : Full S) (hu : u ≠ u^q) (sub : ({u} : Finset K) ⊆ S)
    (cov : S \ T ⊆ sat q {u}) :
    S.card = (q+q % 4)/2 := by
  have hv : Reps q {u} := ⟨fun _ _ => D.period _,by simp [hu]⟩
  rw [size_completed D hS hv sub cov (q % 4 = 3) (by simpa using opposite_sq D hu),
    card_singleton,card_single D hu]
  have := D.half
  split <;> omega

lemma size_none (hS : Full S) (cov : S \ T ⊆ sat q ∅) : S.card = q := by
  have hi : S ⊆ T := by
    intro x hx
    by_contra ht
    simpa [sat] using cov (mem_sdiff.mpr ⟨hx,ht⟩)
  rw [← hS.maximal T D.line hi,D.size]

lemma param_bounds {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : q = p^e) (h : Window 32 q) (a : Pair q u v) (ha : IsSquare (v-u)) :
    let s := param q w (coord q u v*(coord q u v)^q)
    q ≤ 5*s ∧ 3*s ≤ q := by
  have ⟨lt,gt⟩ := middle D hp h a
  have := h.large
  unfold param
  rw [hits_count D a ha]
  dsimp only
  split <;> omega

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

def valid (q : ℕ) (r : K) := r^q = r ∧ r ≠ 0 ∧ r ≠ 1

def occurs (K : Type*) [Field K] (s : ℕ) :=
  ∃ S : Finset K, Full S ∧ S.card = s

variable {p e : ℕ} [Fact p.Prime] [CharP K p]
variable (D : Plane T q w)
include D

lemma outside (h : Window 32 q) : ∃ u : K, u ≠ u^q := by
  by_contra! h₀
  have ht : (univ : Finset K) ⊆ T := fun x _ => (D.fix _).mpr (h₀ _).symm
  have hi := card_le_card ht
  rw [card_univ,D.order,D.size] at hi
  have := h.base
  nlinarith

lemma valid_exists (h : Window 32 q) : ∃ r : K, valid q r := by
  by_contra! hn
  have he : T ⊆ ({0,1} : Finset K) := by
    intro r hr
    simp only [mem_insert,mem_singleton]
    by_contra! h'
    exact hn r ⟨(D.fix _).mp hr,h'.1,h'.2⟩
  have hb := card_le_card he
  rw [D.size,card_pair zero_ne_one] at hb
  exact (by have := h.base;omega)

lemma first : occurs K q := by
  refine ⟨T,full_of_maximal D.negative D.line ?_,D.size⟩
  intro U hU ht
  exact (eq_of_subset_of_card_le ht (by rw [D.size];exact D.bound hU)).symm

lemma second (hp : q = p^e) (h : Window 32 q) : occurs K ((q+q % 4)/2) := by
  obtain ⟨u,hu⟩ := outside D h
  have hv : Reps q {u} := ⟨fun _ _ => D.period _,by simp [hu]⟩
  obtain ⟨S,hs,sub,cov⟩ := complete D hp h hv (by simp [Clique]) (by simp)
  exact ⟨S,hs,size_singleton D hs hu sub cov⟩

lemma realized (hp : q = p^e) (h : Window 32 q) (hr : valid q r) :
    occurs K (param q w r) ∧ q ≤ 5*param q w r ∧ 3*param q w r ≤ q := by
  obtain ⟨u,hu⟩ := outside D h
  obtain ⟨v,a,ha,rfl⟩ := exists_pair D hp h hu hr.1 hr.2.1 hr.2.2
  have hC : Clique {u,v} := by
    have hv : IsSquare (u-v) := (mirror_sq D).mpr ha
    simp [Clique,ha,hv]
  obtain ⟨S,hs,sub,cov⟩ := complete D hp h (a.reps D) hC (by rw [card_pair a.diff.symm])
  exact ⟨⟨S,hs,size_pair D hs a sub cov⟩,param_bounds D hp h a ha⟩

lemma possibilities (hp : 3 ≤ p) (he : 1 ≤ e) (hpow : q = p^e)
    (h : Window 32 q) (hc : Sizes.cutoff 32 (2*32) ≤ q) (hS : Full S) (hs : q ≤ 5*S.card) :
    S.card = q ∨ S.card = (q+q % 4)/2 ∨ ∃ r : K, valid q r ∧ S.card = param q w r := by
  obtain ⟨Z,V,hZ,hn,hV,sub,cov,hc'⟩ := reduction hp he hpow D h hc hS hs
  rw [← hn]
  rcases (show V.card = 0 ∨ V.card = 1 ∨ V.card = 2 by omega) with h0|h1|h2
  · rw [card_eq_zero.mp h0] at cov
    exact Or.inl (size_none D hZ cov)
  · obtain ⟨u,rfl⟩ := card_eq_one.mp h1
    exact Or.inr (Or.inl (size_singleton D hZ (hV.free (mem_singleton_self _)) sub cov))
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp h2
  have a : Pair q u v :=
    ⟨hV.free (mem_insert_self ..),hV.free (by simp),hne.symm,hV.apart v (by simp) u (by simp)⟩
  exact Or.inr (Or.inr ⟨_,⟨norm_fixed D _,a.allowed D⟩,size_pair D hZ a sub cov⟩)

end PaleyThird

end

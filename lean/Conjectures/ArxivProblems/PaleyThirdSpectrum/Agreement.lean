import Mathlib
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Coordinates

/-!
# Agreement of sign vectors

An exterior norm parameter has two roles. It prescribes eligible adjacent
points and also counts the agreement of two balanced sign vectors. This
fixes the real part of a maximal completion. Conjugate admission can be
tested on the represented classes alone.
-/

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

def twist (q : ℕ) (u z x : K) : K := z * ((x-u^q)/(x-u))

variable (D : Plane T q w)
include D

lemma twist_norm (hu : u ≠ u^q) (hx : x ∈ T) :
    twist q u z x * (twist q u z x)^q = z*z^q := by
  unfold twist
  rw [mul_pow,mul_mul_mul_comm,turn_norm D hu hx,mul_one]

lemma twist_inj (hu : u ≠ u^q) (hz : z ≠ 0) : Set.InjOn (twist q u z) ↑T :=
  fun _ hx _ hy e => turn_inj D hu hx hy (mul_left_cancel₀ hz e)

lemma twist_out (hu : u ≠ u^q) (hz : z ≠ 0) : z ∉ T.image (twist q u z) := by
  intro h
  obtain ⟨x,hx,h⟩ := mem_image.mp h
  exact turn_ne D hu hx (mul_left_cancel₀ hz (h.trans (mul_one z).symm))

lemma real_bar (hx : x ∈ T) : IsSquare (x-u^q) ↔ IsSquare (x-u) := by
  simpa only [D.sub,(D.fix x).mp hx] using bar_sq D (x:=x-u)

lemma twist_ratio (h : Pair q u v) (hx : x ∈ T) :
    let a := twist q u (coord q u v) x
    a/(1-a) = (v-u)/(u-u^q)*((x-u^q)/(x-v)) := by
  intro a
  have h₁ := sub_ne_zero.mpr (distinct D.toBase hx h.left)
  have h₂ := sub_ne_zero.mpr (distinct D.toBase hx h.right)
  have h₃ := sub_ne_zero.mpr h.left
  have h₄ := sub_ne_zero.mpr h.apart
  have e : 1-a = (u-u^q)*(x-v)/((v-u^q)*(x-u)) := by
    unfold a twist coord
    field_simp
    ring
  rw [e]
  unfold a twist coord
  field_simp

lemma twist_sign (h : Pair q u v) (hx : x ∈ T) :
    twist q u (coord q u v) x ∈ hits q (coord q u v * (coord q u v)^q) ↔
    (IsSquare (v-u) ↔ (IsSquare (x-u) ↔ IsSquare (x-v))) := by
  have h₁ := sub_ne_zero.mpr (distinct D.toBase hx (flip D h.left))
  have h₂ := sub_ne_zero.mpr (distinct D.toBase hx h.right)
  have h₃ := sub_ne_zero.mpr h.diff
  have h₄ := sub_ne_zero.mpr h.left
  rw [mem_hits,twist_norm D h.left hx, and_iff_right rfl,twist_ratio D h hx,
    mul_sq D (div_ne_zero h₃ h₄) (div_ne_zero h₁ h₂), div_sq D h₃ h₄,div_sq D h₁ h₂,
    real_bar D hx,opposite_sq D h.left]
  tauto

lemma twist_all (hu : u ≠ u^q) (hz : z ≠ 0) (he : y*y^q = z*z^q) :
    y ∈ insert z (T.image (twist q u z)) := by
  by_contra hn
  have hb := circle_bound (q:=q) (r:=z*z^q) (insert y (insert z (T.image (twist q u z))))
    (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact he
      rcases mem_insert.mp ha with rfl|ha
      · rfl
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      exact twist_norm D hu ht)
  rw [card_insert_of_notMem hn, card_insert_of_notMem (twist_out D hu hz),
    card_image_of_injOn (twist_inj D hu hz),D.size] at hb
  omega

lemma count_twists (h : Pair q u v) (ha : IsSquare (v-u)) :
    (hits q (coord q u v * (coord q u v)^q)).card =
      (T.filter fun x => IsSquare (x-u) ↔ IsSquare (x-v)).card + 1 := by
  let z := coord q u v
  let s := T.filter fun x => IsSquare (x-u) ↔ IsSquare (x-v)
  have sub : s ⊆ T := filter_subset _ _
  have he : hits q (z*z^q) = insert z (s.image (twist q u z)) := by
    ext y
    constructor
    · intro hy
      rcases mem_insert.mp (twist_all D h.left h.nz (mem_hits.mp hy).1) with rfl|ht
      · exact mem_insert_self ..
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_filter.mpr
        ⟨hx,((twist_sign D h hx).mp hy).mp ha⟩,rfl⟩)
    · intro hy
      rcases mem_insert.mp hy with rfl|ht
      · exact mem_hits.mpr ⟨rfl,(sign_inf D h).mpr ha⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact (twist_sign D h (sub hx)).mpr
        ⟨fun _ => (mem_filter.mp hx).2, fun _ => ha⟩
  have hz : z ∉ s.image (twist q u z) := fun b =>
    twist_out D h.left h.nz (image_mono (twist q u z) sub b)
  rw [he,card_insert_of_notMem hz,card_image_of_injOn
    ((twist_inj D h.left h.nz).mono (show (↑s : Set K) ⊆ ↑T from fun _ ht => sub ht))]

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

omit [Fintype K] [Field K] in
/-- Double counting an agreement by its two possible signs. -/
lemma agreement (s : Finset K) (a b : K → Prop) [DecidablePred a] [DecidablePred b] :
    (s.filter fun x => a x ↔ b x).card + (s.filter a).card + (s.filter b).card =
      s.card + 2*(s.filter fun x => a x ∧ b x).card := by
  simp only [card_eq_sum_ones,sum_filter,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases ha : a x <;> by_cases hb : b x <;> simp [ha,hb]

variable (D : Plane T q w)
include D

lemma mem_both :
    x ∈ common T {u,v} q w ↔ x ∈ T ∧ IsSquare (x-u) ∧ IsSquare (x-v) := by
  rw [mem_common, and_congr_right_iff]
  intro hx
  simp [D.test hx]

lemma card_single (hu : u ≠ u^q) : (common T {u} q w).card = w := by
  have e : common T {u} q w = T.filter fun x => IsSquare (x-u) := by
    ext x
    rw [mem_common,mem_filter,and_congr_right_iff]
    intro hx
    simp [D.test hx]
  rw [e,signs D hu]

lemma hits_count (h : Pair q u v) (ha : IsSquare (v-u)) :
    (hits q (coord q u v * (coord q u v)^q)).card =
      2*((common T {u,v} q w).card + 1) := by
  have e : common T {u,v} q w = T.filter fun x => IsSquare (x-u) ∧ IsSquare (x-v) := by
    ext x
    rw [mem_both D,mem_filter]
  have hc := agreement T (fun x => IsSquare (x-u)) (fun x => IsSquare (x-v))
  rw [signs D h.left,signs D h.right,D.size,← e] at hc
  rw [count_twists D h ha]
  have := D.half
  omega

variable {p e : ℕ} [Fact p.Prime] [CharP K p]

lemma middle (hp : q = p^e) (h : Window 32 q) (a : Pair q u v) :
    Near 32 q 2 (common T {u,v} q w).card := by
  have hc : ({u,v} : Finset K).card = 2 := card_pair a.diff.symm
  have hb := common_near hp D.toBase h.error (a.reps D) (by rw [hc]; decide)
  rw [hc] at hb
  exact h.cover hb le_rfl (Nat.le_add_right ..)

/-- There is an adjacent representative at *every* nonsingular parameter. -/
lemma exists_pair (hp : q = p^e) (h : Window 32 q) (hu : u ≠ u^q)
    (hf : r^q = r) (hn : r ≠ 0) (ho : r ≠ 1) :
    ∃ v, Pair q u v ∧ IsSquare (v-u) ∧ coord q u v*(coord q u v)^q = r := by
  obtain ⟨z,rfl⟩ := onto D hf
  obtain ⟨v,a,rfl⟩ := decode D hu hn ho
  by_cases ha : IsSquare (v-u)
  · exact ⟨v,a,ha,rfl⟩
  have hm : (common T {u,v} q w).card < w := by
    have hi := (middle D hp h a).1
    have := D.half
    have := h.large
    omega
  have ex : ∃ x ∈ T, IsSquare (x-u) ∧ ¬ IsSquare (x-v) := by
    by_contra! he
    apply not_le.mpr hm
    apply le_trans (signs D hu).symm.le
    apply card_le_card
    intro x hx
    obtain ⟨ht,hp'⟩ := mem_filter.mp hx
    exact (mem_both D).mpr ⟨ht,hp',he x ht hp'⟩
  obtain ⟨x,hx,h₁,h₂⟩ := ex
  have hit := mem_hits.mp ((twist_sign D a hx).mpr (by simp [ha,h₁,h₂]))
  obtain ⟨y,b,hb⟩ := decode D hu (hit.1.trans_ne hn) (hit.1.trans_ne ho)
  refine ⟨y,b,(sign_inf D b).mp ?_,?_⟩
  · rw [hb]
    exact hit.2
  · rw [hb,hit.1]

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

omit [Fintype K] in
lemma size_sat (hV : Reps q V) : (sat q V).card = 2 * V.card := by
  have hi : Set.InjOn (fun v : K => v^q) ↑V := by
    intro x hx y hy e
    simpa only [hV.period _ hx,hV.period _ hy] using congrArg (fun a : K => a^q) e
  have hd : Disjoint V (V.image (·^q)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact hV.apart _ hx _ hy' rfl
  rw [sat,card_union_of_disjoint hd,card_image_of_injOn hi,two_mul]

variable (D : Plane T q w)
include D

lemma mirror_test (hS : Full S) (sub : V ⊆ S)
    (cov : S \ T ⊆ sat q V) (hu : u ∈ V) :
    u^q ∈ S ↔ ∀ v ∈ V, IsSquare (v-u^q) := by
  refine ⟨fun h v hv => hS.clique v (sub hv) _ h,fun h => hS.closed _ ?_⟩
  intro y hy
  apply (mirror_sq D).mpr
  by_cases ht : y ∈ T
  · exact (real_bar D ht).mpr (hS.clique y hy _ (sub hu))
  rcases mem_union.mp (cov (mem_sdiff.mpr ⟨hy,ht⟩)) with hv | hv
  · exact h _ hv
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
  simpa only [D.sub] using (bar_sq D).mpr (hS.clique _ (sub hv') _ (sub hu))

/-- Maximal completions whenever conjugate admission is uniform. -/
lemma size_completed (hS : Full S) (hV : Reps q V) (sub : V ⊆ S)
    (cov : S \ T ⊆ sat q V) (ok : Prop) [Decidable ok]
    (test : ∀ u ∈ V, (∀ v ∈ V, IsSquare (v-u^q)) ↔ ok) :
    S.card = (common T V q w).card + (if ok then 2*V.card else V.card) := by
  have inc : V ⊆ S \ T := fun y hy =>
    mem_sdiff.mpr ⟨sub hy,fun ht => hV.free hy ((D.fix y).mp ht).symm⟩
  have e : S ∩ T = common T V q w :=
    (D.intersection hS).trans (Subset.antisymm (common_anti inc) (common_sat hV cov))
  have mem (u : K) (hu : u ∈ V) := (mirror_test D hS sub cov hu).trans (test _ hu)
  rw [← e,← card_sdiff_add_card_inter S T,add_comm]
  by_cases h : ok
  · have ex : S \ T = sat q V := by
      apply Subset.antisymm cov
      intro y hy
      rcases mem_union.mp hy with ha|ha
      · exact inc ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_sdiff.mpr ⟨(mem x hx).mpr h,
        fun ht => flip D (hV.free hx) ((D.fix _).mp ht).symm⟩
    rw [ex,size_sat hV,ite_eq_left h]
  · have ex : S \ T = V := by
      refine Subset.antisymm ?_ inc
      intro y hy
      rcases mem_union.mp (cov hy) with ha|ha
      · exact ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact False.elim (h ((mem x hx).mp (mem_sdiff.mp hy).1))
    rw [ex,ite_eq_right h]

lemma complete {p : ℕ} [Fact p.Prime] [CharP K p] {e : ℕ} (hp : q = p^e)
    (h : Window 32 q) (hV : Reps q V) (hC : Clique V) (hn : V.card ≤ 2) :
    ∃ S, Full S ∧ V ⊆ S ∧ S \ T ⊆ sat q V := by
  obtain ⟨S,hS,hs⟩ := extend_full D.negative (D.combine hC)
  have he := D.confined hp h hV (by omega) hS.clique hs
  refine ⟨S,hS,subset_union_left.trans hs,?_⟩
  intro x hx
  have hm := mem_sdiff.mp hx
  exact (mem_union.mp (he hm.1)).resolve_left fun hz => hm.2 (mem_common.mp hz).1

end PaleyThird

end

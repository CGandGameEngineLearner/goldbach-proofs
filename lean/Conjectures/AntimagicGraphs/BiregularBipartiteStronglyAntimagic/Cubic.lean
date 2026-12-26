import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-!
We only need one matching edge for every three vertices, so it suffices
to forbid augmenting paths of lengths one and three. No edge colouring
theorem for multigraphs is required.
-/

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    (B : Board X Y E 2 3)

def loose (M : Finset X) := (univ : Finset Y) \ (univ.filter (fun e => B.L e ∈ M)).image B.R

theorem mem_loose {M : Finset X} {y : Y} : y ∈ B.loose M ↔ B.Free M y := by
  simp [loose,Free]
  aesop

noncomputable def reach (M : Finset X) (y : Y) :=
    univ.filter (fun e => B.R e = y ∧ B.R (B.mate e) ∈ B.loose M)

variable {B} {M : Finset X}

theorem Matching.count (h : B.Matching M) :
    (B.loose M).card + M.card*2 = Fintype.card Y := by
  have hin : Set.InjOn B.R ((univ.filter (fun e => B.L e ∈ M)) : Finset E) :=
    fun _ hi _ hj => h (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold loose
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_image_of_injOn hin,
    Far.fiber_count B.L 2 B.left_deg]
  have hx := card_le_univ ((univ.filter (fun e => B.L e ∈ M)).image B.R)
  rw [card_image_of_injOn hin,Far.fiber_count B.L 2 B.left_deg] at hx
  omega

theorem reach_small {a : E} (ha : B.L a ∈ M) : (B.reach M (B.R a)).card ≤ 2 := by
  have hs : insert a (B.reach M (B.R a)) ⊆ univ.filter (fun e => B.R e = B.R a) := by
    refine insert_subset (by simp) ?_
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩
  have hn : a ∉ B.reach M (B.R a) := by
    intro he
    exact (B.mem_loose.mp (mem_filter.mp he).2.2) _ rfl (by rw [B.mateL]; exact ha)
  have hc := card_le_card hs
  rw [B.right_deg,card_insert_of_notMem hn] at hc
  omega

theorem MaxMatch.reach_bound (h : B.MaxMatch M) {a b : E} (ha : B.L a ∈ M)
    (hl : B.L a = B.L b) (hn : a ≠ b) :
    (B.reach M (B.R a)).card + (B.reach M (B.R b)).card ≤ 3 := by
  have hu := reach_small ha
  have hv := reach_small (show B.L b ∈ M from hl ▸ ha)
  have hr : B.R a ≠ B.R b := fun he => hn (B.inj hl he)
  by_cases u : (B.reach M (B.R a)).Nonempty
  · by_cases v : (B.reach M (B.R b)).Nonempty
    · obtain ⟨e,he⟩ := u
      obtain ⟨f,hf⟩ := v
      have hx (i j : E) (hi : i ∈ B.reach M (B.R a)) (hj : j ∈ B.reach M (B.R b)) :
          B.R (B.mate i) = B.R (B.mate j) :=
        h.augment ha hl hr (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
          (B.mem_loose.mp (mem_filter.mp hi).2.2) (B.mem_loose.mp (mem_filter.mp hj).2.2)
      have hd : Disjoint (B.reach M (B.R a)) (B.reach M (B.R b)) :=
        disjoint_left.mpr fun i hi hj => hr
          ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hj).2.1)
      have hs : (B.reach M (B.R a) ∪ B.reach M (B.R b)).image B.mate ⊆
          univ.filter (fun i => B.R i = B.R (B.mate f)) := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_union.mp hj with hj|hj
        · exact hx j f hj hf
        · exact (hx e j he hj).symm.trans (hx e f he hf)
      have hc := card_le_card hs
      rwa [B.right_deg,card_image_of_injective _ B.mate_bij.1,card_union_of_disjoint hd] at hc
    · rw [not_nonempty_iff_eq_empty.mp v,card_empty]; omega
  · rw [not_nonempty_iff_eq_empty.mp u,card_empty]; omega

theorem MaxMatch.bound (h : B.MaxMatch M) : (B.loose M).card ≤ M.card := by
  let P := univ.filter (fun e => B.L e ∈ M)
  let Q := univ.filter (fun e => B.R (B.mate e) ∈ B.loose M)
  have hin : Set.InjOn B.R P := fun _ hi _ hj => h.1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have eq : (Q.image B.mate) = univ.filter (fun e => B.R e ∈ B.loose M) := by
    ext e
    simp only [mem_image,mem_filter,mem_univ,true_and,Q]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hi
      exact ⟨B.mate e,by rw [B.mate_inv]; exact hi,B.mate_inv e⟩
  have heq := congrArg Finset.card eq
  rw [card_image_of_injective _ B.mate_bij.1,Far.fiber_count B.R 3 B.right_deg] at heq
  have covered : ∀ e ∈ Q, B.R e ∈ P.image B.R := by
    intro e he
    by_contra hn
    apply h.block e _ (B.mem_loose.mp (mem_filter.mp he).2)
    exact B.mem_loose.mp (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  have hsum : Q.card = ∑ e ∈ P, (B.reach M (B.R e)).card := by
    rw [card_eq_sum_card_fiberwise covered, sum_image hin]
    refine sum_congr rfl fun e _ => ?_
    congr 1
    ext i
    simp [Q,reach,and_comm]
  have hup : ∑ e ∈ P, (B.reach M (B.R e)).card ≤ ∑ _x ∈ M, 3 := by
    have hh : ∀ e ∈ P, B.L e ∈ M := fun _ he => (mem_filter.mp he).2
    rw [← sum_fiberwise_of_maps_to hh]
    apply sum_le_sum
    intro x hx
    obtain ⟨a,b,hn,ha,hb⟩ := B.exists_two x
    have hs : P.filter (fun e => B.L e = x) = {a,b} := by
      rw [← B.two_row hn ha hb]
      ext e
      simp [P]
      exact fun he => he ▸ hx
    rw [hs,sum_pair hn]
    exact h.reach_bound (ha.symm ▸ hx) (ha.trans hb.symm) hn
  rw [sum_const,smul_eq_mul] at hup
  omega

end BAM.Board

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    (B : Board X Y E 2 3)

structure Tint (M : Finset X) where
  d : E → Fin 3
  bij : Function.Bijective (fun i => (B.R i, d i))
  mono : ∀ i, d i = d (B.mate i) → d i = 0
  marks : ∀ i, B.L i ∈ M ↔ d i = 0 ∧ d (B.mate i) = 0

variable {B} {M : Finset X}

theorem MaxMatch.marks (h : B.MaxMatch M) :
    ∃ m : Y → E, (∀ y, B.R (m y) = y) ∧ ∀ e, B.L e ∈ M → m (B.R e) = e := by
  classical
  have hh : ∀ y, ∃ e, B.R e = y ∧ (¬ B.Free M y → B.L e ∈ M) := by
    intro y
    by_cases hy : B.Free M y
    · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (univ.filter (fun i => B.R i = y)).card by
        rw [B.right_deg]; decide)
      exact ⟨e,(mem_filter.mp he).2,fun hn => (hn hy).elim⟩
    · have hu : ∃ i, B.R i = y ∧ B.L i ∈ M := by simpa [Free] using hy
      obtain ⟨i,hi,hm⟩ := hu
      exact ⟨i,hi,fun _ => hm⟩
  choose m hr hm using hh
  exact ⟨m,hr,fun e he => h.1 (hm _ (fun hy => hy e rfl he)) he (hr _)⟩

theorem MaxMatch.paint (h : B.MaxMatch M) : Nonempty (B.Tint M) := by
  classical
  obtain ⟨m,hr,hm⟩ := h.marks
  have hi : Function.Injective m := Function.LeftInverse.injective hr
  let U := (univ.image m)ᶜ
  have hu (e : E) : e ∉ U ↔ m (B.R e) = e := by
    simp [U]
    constructor
    · rintro ⟨y,rfl⟩
      rw [hr]
    · exact fun he => ⟨_,he⟩
  have h2 : ∀ x, (univ.filter (fun e : U => B.L e = x)).card ≤ 2 := by
    intro x
    rw [Far.subtype_fiber]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (B.left_deg x).le
  have h3 : ∀ y, (univ.filter (fun e : U => B.R e = y)).card ≤ 2 := by
    intro y
    exact (Far.residual_count B.R m hi 2 1 B.right_deg (fun v => by rw [card_filter]; simp [hr]) y).le
  obtain ⟨c,hc,hc'⟩ := bip_factors (fun e : U => B.L e) (fun e : U => B.R e) 2 h2 h3
  let d (e : E) : Fin 3 := if he : e ∈ U then (c ⟨e,he⟩).succ else 0
  have hd (e : E) : d e = 0 ↔ m (B.R e) = e := by
    rw [← hu]
    by_cases he : e ∈ U <;> simp [he,d]
  have hd' (e i : E) (he : d e = d i) (hn : d e ≠ 0) :
      (B.L e = B.L i ∨ B.R e = B.R i) → e = i := by
    have h1 : e ∈ U := by by_contra h; exact hn ((hd e).mpr ((hu e).mp h))
    have h2 : i ∈ U := by by_contra h; exact hn (he.trans ((hd i).mpr ((hu i).mp h)))
    have cc : c ⟨e,h1⟩ = c ⟨i,h2⟩ := by simpa [d,h1,h2] using he
    rintro (hl|hr)
    · exact congrArg Subtype.val (hc (a₁:=⟨e,h1⟩) (a₂:=⟨i,h2⟩) (Prod.ext hl cc))
    · exact congrArg Subtype.val (hc' (a₁:=⟨e,h1⟩) (a₂:=⟨i,h2⟩) (Prod.ext hr cc))
  refine ⟨⟨d,?_,?_,?_⟩⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [B.card_right]⟩
    intro i j he
    have e : d i = d j := congrArg Prod.snd he
    have r : B.R i = B.R j := congrArg Prod.fst he
    by_cases h0 : d i = 0
    · exact ((hd _).mp h0).symm.trans ((congrArg m r).trans ((hd _).mp (e.symm.trans h0)))
    · exact hd' i j e h0 (.inr r)
  · intro e he
    by_contra hn
    exact B.mate_ne e (hd' _ _ he hn (.inl (B.mateL e).symm)).symm
  · intro i
    rw [hd,hd]
    constructor
    · intro h
      exact ⟨hm i h,hm _ (by rwa [B.mateL])⟩
    · rintro ⟨hi,hj⟩
      by_contra hni
      have hf {e : E} (he : m (B.R e) = e) (hn : B.L e ∉ M) : B.Free M (B.R e) := by
        intro j hr hj
        have heq := (hm _ hj).symm.trans ((congrArg m hr).trans he)
        exact hn (heq ▸ hj)
      exact h.block i (hf hi hni) (hf hj (by rwa [B.mateL]))

namespace Tint
variable (C : B.Tint M)

def shade (k : Fin 3) := univ.filter (fun i => C.d i = k)

noncomputable def hot := (C.shade 1).filter (fun i => C.d (B.mate i) = 0)
noncomputable def cold := (C.shade 2).filter (fun i => C.d (B.mate i) = 0)

theorem shade_card (k : Fin 3) : (C.shade k).card = Fintype.card Y := by
  have hh : Function.Bijective (fun e => (C.d e,B.R e)) := (Equiv.prodComm Y (Fin 3)).bijective.comp C.bij
  exact Far.fiber_of_pair C.d B.R hh k

theorem mem_hot {e : E} : e ∈ C.hot ↔ C.d e = 1 ∧ C.d (B.mate e) = 0 := by
  simp [hot,shade]
theorem mem_cold {e : E} : e ∈ C.cold ↔ C.d e = 2 ∧ C.d (B.mate e) = 0 := by
  simp [cold,shade]

end Tint
end BAM.Board

namespace BAM.Board.Tint
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    {B : Board X Y E 2 3} {M : Finset X} (C : B.Tint M)

theorem diff {e : E} (h : C.d e ≠ 0) : C.d e ≠ C.d (B.mate e) :=
  fun he => h (C.mono e he)

theorem liveH {e : E} : e ∈ C.shade 1 \ C.hot ↔ C.d e = 1 ∧ C.d (B.mate e) = 2 := by
  by_cases he : C.d e = 1
  · have hn := C.diff (e:=e) (by omega)
    simp only [mem_sdiff,C.mem_hot,shade,mem_filter,mem_univ,true_and]
    omega
  · simp [shade,he]

theorem liveL {e : E} : e ∈ C.shade 2 \ C.cold ↔ C.d e = 2 ∧ C.d (B.mate e) = 1 := by
  by_cases he : C.d e = 2
  · have hn := C.diff (e:=e) (by omega)
    simp only [mem_sdiff,C.mem_cold,shade,mem_filter,mem_univ,true_and]
    omega
  · simp [shade,he]

theorem balance : C.hot.card = C.cold.card := by
  have hc : (C.shade 1 \ C.hot).card = (C.shade 2 \ C.cold).card := by
    apply card_bij (fun i _ => B.mate i)
    · intro i hi
      rw [C.liveH] at hi
      rw [C.liveL,B.mate_inv]
      exact hi.symm
    · exact fun _ _ _ _ he => B.mate_bij.1 he
    · intro i hi
      rw [C.liveL] at hi
      exact ⟨B.mate i,by rw [C.liveH,B.mate_inv]; exact hi.symm,B.mate_inv _⟩
  have hs : C.hot ⊆ C.shade 1 := filter_subset _ _
  have ht : C.cold ⊆ C.shade 2 := filter_subset _ _
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,C.shade_card,C.shade_card] at hc
  have hm := card_le_card hs
  have hn := card_le_card ht
  rw [C.shade_card] at hm hn
  omega

theorem total : Fintype.card Y = 2 * (M.card + C.hot.card) := by
  let A := univ.filter (fun i => B.L i ∈ M)
  have hd : Disjoint C.hot C.cold := by
    refine disjoint_left.mpr fun e u v => ?_
    have := (C.mem_hot.mp u).1
    have := (C.mem_cold.mp v).1
    omega
  have hh {e : E} (he : e ∈ C.hot ∪ C.cold) : C.d (B.mate e) = 0 ∧ C.d e ≠ 0 := by
    rw [mem_union,C.mem_hot,C.mem_cold] at he
    omega
  have hd' : Disjoint A ((C.hot ∪ C.cold).image B.mate) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    have hu := ((C.marks _).mp (mem_filter.mp hi).2).2
    rw [B.mate_inv] at hu
    exact (hh he).2 hu
  have he : C.shade 0 = A ∪ ((C.hot ∪ C.cold).image B.mate) := by
    ext e
    simp only [shade,mem_filter,mem_univ,true_and,mem_union,A,C.marks]
    constructor
    · intro hr
      by_cases ht : C.d (B.mate e) = 0
      · exact Or.inl ⟨hr,ht⟩
      · right
        refine mem_image.mpr ⟨B.mate e,?_,B.mate_inv _⟩
        rw [mem_union,C.mem_hot,C.mem_cold,B.mate_inv]
        omega
    · rintro (h|h)
      · exact h.1
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact (hh ha).1
  have hc := congrArg Finset.card he
  rw [C.shade_card,card_union_of_disjoint hd',card_image_of_injective _ B.mate_bij.1,
      card_union_of_disjoint hd,← C.balance] at hc
  unfold A at hc
  rw [Far.fiber_count B.L 2 B.left_deg] at hc
  omega

theorem room (hm : B.MaxMatch M) : 2 * C.hot.card ≤ M.card := by
  have := hm.bound
  have := hm.1.count
  have := C.total
  omega

theorem covered (hm : B.MaxMatch M) {e : E} (he : e ∈ C.hot) :
    ∃ i, B.L i ∈ M ∧ B.R i = B.R e := by
  obtain ⟨h1,h2⟩ := C.mem_hot.mp he
  by_contra! hn
  apply hm.block e (fun i hr hi => hn i hi hr)
  intro i hr hi
  have h0 := ((C.marks i).mp hi).1
  have heq : i = B.mate e := C.bij.1 (Prod.ext hr (h0.trans h2.symm))
  have h := ((C.marks i).mp hi).2
  rw [heq,B.mate_inv,h1] at h
  contradiction

theorem choose_partner [Nonempty E] : ∃ q : E → E, Set.BijOn q C.hot C.cold := by
  classical
  apply C.hot.finite_toSet.exists_bijOn_of_encard_eq
  simp [Set.encard_coe_eq_coe_finsetCard,C.balance]

theorem partner {q : E → E} (hq : Set.BijOn q C.hot C.cold) :
    ∃ w : E → E, Set.BijOn w (C.shade 1) (C.shade 2) ∧
      (∀ e ∈ C.hot, w e = q e) ∧ (∀ e ∈ C.shade 1 \ C.hot, w e = B.mate e) := by
  let w (e : E) := if e ∈ C.hot then q e else B.mate e
  have hh : ∀ e ∈ C.hot, w e = q e := fun _ he => if_pos he
  have ht : ∀ e ∈ C.shade 1 \ C.hot, w e = B.mate e :=
    fun _ he => if_neg (mem_sdiff.mp he).2
  have u : Set.BijOn w C.hot C.cold := hq.congr fun e he => (hh e he).symm
  have v : Set.BijOn w (C.shade 1 \ C.hot : Finset E) (C.shade 2 \ C.cold : Finset E) := by
    refine ⟨?_,?_,?_⟩
    · intro e he
      rw [ht e he]
      exact C.liveL.mpr (by rw [B.mate_inv]; exact (C.liveH.mp he).symm)
    · intro e he i hi h
      rw [ht e he,ht i hi] at h
      exact B.mate_bij.1 h
    · intro e he
      have h : B.mate e ∈ C.shade 1 \ C.hot :=
        C.liveH.mpr (by rw [B.mate_inv]; exact (C.liveL.mp he).symm)
      exact ⟨_,h,(ht _ h).trans (B.mate_inv e)⟩
  refine ⟨w,?_,hh,ht⟩
  have hu := u.union v (by
    intro e he i hi h
    rcases he with he|he <;> rcases hi with hi|hi
    · exact u.injOn he hi h
    · exact ((mem_sdiff.mp (v.mapsTo hi)).2 (h ▸ (u.mapsTo he : w e ∈ C.cold))).elim
    · exact ((mem_sdiff.mp (v.mapsTo he)).2 (h.symm ▸ (u.mapsTo hi : w i ∈ C.cold))).elim
    · exact v.injOn he hi h)
  rw [← coe_union,← coe_union,union_sdiff_of_subset
    (show C.hot ⊆ C.shade 1 from filter_subset _ _),union_sdiff_of_subset
    (show C.cold ⊆ C.shade 2 from filter_subset _ _)] at hu
  exact hu

end BAM.Board.Tint

/-!
Only the matching edges reached by a distinguished high flag have to be
assigned large indices. Assign small indices of the same parity in the reverse
order. The index gaps are then distinct positive even numbers.
-/
namespace BAM.Cubic
open Finset
variable {X E : Type} [DecidableEq X] [DecidableEq E]

theorem reverse_slots (H : Finset E) (t : E → ℕ) (b : ℕ)
    (hb : ∀ e ∈ H, b + 2 * H.card < t e) :
    ∃ j : E → ℕ, Set.InjOn j H ∧ (∀ e ∈ H, b < j e ∧ j e ≤ b + 2 * H.card ∧ j e % 2 = t e % 2) ∧
      Set.InjOn (fun e => t e - j e) H := by
  induction H using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha,hmax⟩ := exists_max_image S t hs
      have hc := card_erase_of_mem ha
      have hp := card_pos.mpr hs
      have hh : ∀ e ∈ S.erase a, b + 2 + 2 * (S.erase a).card < t e := by
        intro e he
        have := hb e (mem_of_mem_erase he)
        omega
      obtain ⟨g,hi,hl,hd⟩ := ih (S.erase a) (erase_ssubset ha) (b+2) hh
      let u := b + 1 + (t a + b + 1) % 2
      have hu : b < u ∧ u ≤ b+2 ∧ u % 2 = t a % 2 := by unfold u; omega
      let j (e : E) := if e = a then u else g e
      have ja : j a = u := if_pos rfl
      have je (e : E) (hn : e ≠ a) : j e = g e := if_neg hn
      have hj (e : E) (he : e ∈ S) (hn : e ≠ a) : j a < j e ∧ t e - j e < t a - j a := by
        have := hl e (mem_erase.mpr ⟨hn,he⟩)
        have := hmax e he
        have := hb e he
        rw [ja,je e hn]
        omega
      refine ⟨j,?_,?_,?_⟩
      · intro e he f hf eq
        by_cases h : e = a
        · subst e
          by_contra h
          exact (hj f hf (Ne.symm h)).1.ne eq
        by_cases k : f = a
        · subst f
          exact ((hj e he h).1.ne eq.symm).elim
        rw [je e h,je f k] at eq
        exact hi (mem_erase.mpr ⟨h,he⟩) (mem_erase.mpr ⟨k,hf⟩) eq
      · intro e he
        by_cases h : e = a
        · subst e; rw [ja]; omega
        rw [je e h]
        have := hl e (mem_erase.mpr ⟨h,he⟩)
        omega
      · intro e he f hf eq
        dsimp only at eq
        by_cases h : e = a
        · subst e
          by_contra h
          exact (hj f hf (Ne.symm h)).2.ne eq.symm
        by_cases k : f = a
        · subst f
          exact ((hj e he h).2.ne eq).elim
        rw [je e h,je f k] at eq
        exact hd (mem_erase.mpr ⟨h,he⟩) (mem_erase.mpr ⟨k,hf⟩) eq
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨t,by simp,by simp,by simp⟩

structure Slots (M : Finset X) (H : Finset E) (x : E → X) (i : X → ℕ) (j : E → ℕ) : Prop where
  inj : Set.InjOn i M
  small : Set.InjOn j H
  dis : ∀ a ∈ M, ∀ e ∈ H, i a ≠ j e
  bound : ∀ a ∈ M, 1 ≤ i a ∧ i a ≤ M.card + H.card
  range : ∀ e ∈ H, 1 ≤ j e ∧ j e ≤ M.card + H.card
  parity : ∀ e ∈ H, j e < i (x e) ∧ j e % 2 = i (x e) % 2
  diff : Set.InjOn (fun e => i (x e) - j e) H

theorem indexing (M : Finset X) (H : Finset E) (x : E → X)
    (hx : ∀ e ∈ H, x e ∈ M) (hs : 2 * H.card ≤ M.card) :
    ∃ i j, Slots M H x i j := by
  let A := H.image x
  have ha : A ⊆ M := by rintro a h; obtain ⟨e,he,rfl⟩ := mem_image.mp h; exact hx e he
  have hc : A.card ≤ H.card := card_image_le
  let n := M.card + H.card
  let K := Icc (2*H.card+1) (2*H.card+A.card)
  have hk : K.card = A.card := by unfold K; rw [Nat.card_Icc]; omega
  obtain ⟨t,ht⟩ := A.finite_toSet.exists_bijOn_of_encard_eq
    (t:=(K : Set ℕ)) (by simp [Set.encard_coe_eq_coe_finsetCard,hk])
  have ht' (a : X) (ha : a ∈ A) : 2*H.card < t a ∧ t a ≤ n := by
    have := mem_Icc.mp (ht.mapsTo ha : t a ∈ K)
    unfold n; omega
  have ax (e : E) (he : e ∈ H) : x e ∈ A := mem_image_of_mem _ he
  obtain ⟨j,hj,hb,hd⟩ := reverse_slots H (fun e => t (x e)) 0
    (by intro e he; simpa using (ht' _ (ax e he)).1)
  simp only [zero_add] at hb hd
  let D := K ∪ H.image j
  have hdis : Disjoint K (H.image j) := by
    refine disjoint_left.mpr ?_
    intro k h hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    have := mem_Icc.mp h
    have := hb e he
    omega
  have bound : D ⊆ Icc 1 n := by
    intro k hk
    rw [mem_Icc]
    rcases mem_union.mp hk with h|h
    · have := mem_Icc.mp (show k ∈ K from h)
      unfold n; omega
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      have := hb e he
      unfold n; omega
  let J := Icc 1 n \ D
  have hsize : (M \ A).card = J.card := by
    unfold J
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset bound,Nat.card_Icc]
    unfold D n
    rw [card_union_of_disjoint hdis,hk,card_image_of_injOn hj]
    omega
  obtain ⟨g,hg⟩ := (M \ A).finite_toSet.exists_bijOn_of_encard_eq
    (t:=(J : Set ℕ)) (by simpa only [Set.encard_coe_eq_coe_finsetCard,hsize])
  let i (a : X) := if a ∈ A then t a else g a
  have it : ∀ a ∈ A, i a = t a := fun a h => if_pos h
  have ig (a : X) (h : a ∈ M) (hn : a ∉ A) : i a ∈ J := by
    unfold i
    rw [if_neg hn]
    exact hg.mapsTo (mem_sdiff.mpr ⟨h,hn⟩)
  have ik (a : X) (h : a ∈ A) : i a ∈ K := by rw [it a h]; exact ht.mapsTo h
  have hne (a b : X) (hu : a ∈ A) (hv : b ∈ M) (hw : b ∉ A) : i a ≠ i b := by
    intro he
    exact (mem_sdiff.mp (ig b hv hw)).2 (mem_union_left _ (he ▸ ik a hu))
  refine ⟨i,j,⟨?_,hj,?_,?_,?_,?_,?_⟩⟩
  · intro a hu b hv he
    by_cases u : a ∈ A
    · by_cases v : b ∈ A
      · rw [it a u,it b v] at he
        exact ht.injOn u v he
      · exact (hne _ _ u hv v he).elim
    by_cases v : b ∈ A
    · exact (hne _ _ v hu u he.symm).elim
    simp only [i,if_neg u,if_neg v] at he
    exact hg.injOn (mem_sdiff.mpr ⟨hu,u⟩) (mem_sdiff.mpr ⟨hv,v⟩) he
  · intro a h e he eq
    have hjm : i a ∈ H.image j := eq.symm ▸ mem_image_of_mem j he
    by_cases u : a ∈ A
    · exact disjoint_left.mp hdis (ik a u) hjm
    · exact (mem_sdiff.mp (ig a h u)).2 (mem_union_right _ hjm)
  · intro a h
    apply mem_Icc.mp
    by_cases u : a ∈ A
    · exact bound (mem_union_left _ (ik a u))
    · exact (mem_sdiff.mp (ig a h u)).1
  · intro e he
    exact mem_Icc.mp (bound (mem_union_right _ (mem_image_of_mem _ he)))
  · intro e he
    rw [it _ (ax e he)]
    exact ⟨(hb e he).2.1.trans_lt (ht' _ (ax e he)).1,(hb e he).2.2⟩
  · intro e he f hf eq
    dsimp only at eq
    rw [it _ (ax e he),it _ (ax f hf)] at eq
    exact hd he hf eq

end BAM.Cubic

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    (B : Board X Y E 2 3)

noncomputable def side (e : E) : ℕ := if Fintype.equivFin E e < Fintype.equivFin E (B.mate e) then 1 else 0

theorem side_le (e : E) : B.side e ≤ 1 := by unfold side; split <;> omega

theorem side_add (e : E) : B.side e + B.side (B.mate e) = 1 := by
  have h : Fintype.equivFin E e ≠ Fintype.equivFin E (B.mate e) :=
    (Fintype.equivFin E).injective.ne (B.mate_ne e).symm
  unfold side
  rw [B.mate_inv]
  rcases lt_or_gt_of_ne h with h|h <;> simp [h,h.not_gt]

namespace Tint
variable {B} {M : Finset X} (C : B.Tint M)

noncomputable def pick (y : Y) : E := (C.bij.surjective (y,0)).choose

theorem pickR (y : Y) : B.R (C.pick y) = y :=
  congrArg Prod.fst (C.bij.surjective (y,0)).choose_spec

theorem pickD (y : Y) : C.d (C.pick y) = 0 :=
  congrArg Prod.snd (C.bij.surjective (y,0)).choose_spec

theorem pickEq (e : E) (h : C.d e = 0) : C.pick (B.R e) = e :=
  C.bij.injective (Prod.ext (C.pickR _) ((C.pickD _).trans h.symm))

theorem target (hm : B.MaxMatch M) {e : E} (he : e ∈ C.hot) :
    B.L (C.pick (B.R e)) ∈ M := by
  obtain ⟨i,hi,h⟩ := C.covered hm he
  rw [← h, C.pickEq i ((C.marks i).mp hi).1]
  exact hi

noncomputable def point (e : E) := B.L (C.pick (B.R e))
noncomputable def sign (e : E) := B.side (C.pick (B.R e))

structure Assigned (q : E → E) (i : X → ℕ) (j : E → ℕ) (A : Y → ℕ) : Prop where
  slots : Cubic.Slots M C.hot C.point i j
  fixed : ∀ e, B.L e ∈ M → A (B.R e) = 2*i (B.L e) - B.side e
  first : ∀ e ∈ C.hot, A (B.R (B.mate e)) = 2*j e - C.sign e
  last : ∀ e ∈ C.hot, A (B.R (B.mate (q e))) = 2*j e - (1-C.sign e)

theorem assign [Nonempty E] (hm : B.MaxMatch M) {q : E → E} (hq : Set.BijOn q C.hot C.cold) :
    ∃ i j A, C.Assigned q i j A := by
  obtain ⟨i,j,hs⟩ := Cubic.indexing M C.hot C.point
    (fun _ he => C.target hm he) (C.room hm)
  let p := Function.invFunOn q C.hot
  have hp : ∀ e ∈ C.hot, p (q e) = e := fun _ he => hq.injOn.leftInvOn_invFunOn he
  let f (a : E) :=
    if B.L a ∈ M then 2*i (B.L a) - B.side a
    else if C.d (B.mate a) = 1 then 2*j (B.mate a) - C.sign (B.mate a)
    else 2*j (p (B.mate a)) - (1-C.sign (p (B.mate a)))
  refine ⟨i,j,f ∘ C.pick,hs,?_,?_,?_⟩
  · intro e h
    rw [Function.comp_apply,C.pickEq e ((C.marks e).mp h).1]
    simp [f,h]
  · intro e he
    obtain ⟨u,v⟩ := C.mem_hot.mp he
    have hn : B.L (B.mate e) ∉ M := by rw [C.marks,B.mate_inv,u]; simp
    rw [Function.comp_apply,C.pickEq _ v]
    simp [f,hn,B.mate_inv e,u]
  · intro e he
    obtain ⟨u,v⟩ := C.mem_cold.mp (hq.mapsTo he)
    have hn : B.L (B.mate (q e)) ∉ M := by rw [C.marks,B.mate_inv,u]; simp
    rw [Function.comp_apply,C.pickEq _ v]
    simp [f,hn,B.mate_inv (q e),u,hp e he]

theorem classify {q : E → E} (hq : Set.BijOn q C.hot C.cold) (y : Y) :
    (∃ e, B.L e ∈ M ∧ y = B.R e) ∨
      ∃ e ∈ C.hot, y = B.R (B.mate e) ∨ y = B.R (B.mate (q e)) := by
  by_cases hu : B.L (C.pick y) ∈ M
  · exact Or.inl ⟨_,hu,(C.pickR y).symm⟩
  right
  rw [C.marks,C.pickD] at hu
  by_cases h : C.d (B.mate (C.pick y)) = 1
  · exact ⟨_,C.mem_hot.mpr ⟨h,by rw [B.mate_inv,C.pickD]⟩,Or.inl (by rw [B.mate_inv,C.pickR])⟩
  have hc : B.mate (C.pick y) ∈ C.cold :=
    C.mem_cold.mpr ⟨by omega,by rw [B.mate_inv,C.pickD]⟩
  obtain ⟨e,he,eq⟩ := hq.surjOn hc
  exact ⟨_,he,.inr (by rw [eq,B.mate_inv,C.pickR])⟩

end Tint
end BAM.Board

namespace BAM.Board.Tint
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    {B : Board X Y E 2 3} {M : Finset X} {C : B.Tint M}
    {q : E → E} {i : X → ℕ} {j : E → ℕ} {A : Y → ℕ}

theorem sign_le (C : B.Tint M) (e : E) : C.sign e ≤ 1 := B.side_le _

namespace Assigned

variable (r : C.Assigned q i j A)
include r

theorem bounds (hq : Set.BijOn q C.hot C.cold) (y : Y) :
    1 ≤ A y ∧ A y ≤ Fintype.card Y := by
  have ht := C.total
  rcases C.classify hq y with ⟨e,h,rfl⟩|⟨e,h,hy⟩
  · have := r.slots.bound _ h
    have := B.side_le e
    rw [r.fixed e h]; omega
  · have := r.slots.range _ h
    have := C.sign_le e
    rcases hy with rfl|rfl
    · rw [r.first e h]; omega
    · rw [r.last e h]; omega

theorem cross (a e : E) (ha : B.L a ∈ M) (he : e ∈ C.hot) (y : Y)
    (hy : y = B.R (B.mate e) ∨ y = B.R (B.mate (q e))) : A (B.R a) ≠ A y := by
  have := r.slots.bound _ ha
  have := r.slots.range _ he
  have := r.slots.dis _ ha _ he
  have := B.side_le a
  have := C.sign_le e
  rw [r.fixed a ha]
  rcases hy with rfl|rfl
  · rw [r.first e he]; omega
  · rw [r.last e he]; omega

theorem inj (hq : Set.BijOn q C.hot C.cold) : Function.Injective A := by
  intro y z eq
  rcases C.classify hq y with ⟨a,ha,rfl⟩|⟨a,ha,hy⟩ <;>
    rcases C.classify hq z with ⟨b,hb,rfl⟩|⟨b,hb,hz⟩
  · have := r.slots.bound _ ha
    have := r.slots.bound _ hb
    have := B.side_le a
    have := B.side_le b
    rw [r.fixed a ha,r.fixed b hb] at eq
    have hl : B.L a = B.L b := r.slots.inj ha hb (by omega)
    rcases B.eq_or_mate hl with h|h
    · rw [h]
    · subst a
      have := B.side_add b
      omega
  · exact (r.cross a b ha hb z hz eq).elim
  · exact (r.cross b a hb ha y hy eq.symm).elim
  · have := r.slots.range _ ha
    have := r.slots.range _ hb
    have := C.sign_le a
    have := C.sign_le b
    have hj : j a = j b := by
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp only [r.first a ha,r.first b hb,r.last a ha,r.last b hb] at eq <;> omega
    have he := r.slots.small ha hb hj
    subst b
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | rfl | rw [r.first a ha,r.last a ha] at eq; omega

theorem match_sum {e : E} (he : B.L e ∈ M) :
    A (B.R e) + A (B.R (B.mate e)) + 1 = 4*i (B.L e) := by
  rw [r.fixed _ he,r.fixed _ (show B.L (B.mate e) ∈ M by rwa [B.mateL]),B.mateL]
  have := B.side_add e
  have := r.slots.bound _ he
  omega

theorem error_one {e : E} (he : e ∈ C.hot) :
    A (B.R (B.mate e)) + 1 = A (B.R (B.mate (q e))) ∨
      A (B.R (B.mate (q e))) + 1 = A (B.R (B.mate e)) := by
  rw [r.first _ he,r.last _ he]
  have := C.sign_le e
  have := r.slots.range _ he
  omega

theorem step (hm : B.MaxMatch M) {e : E} (he : e ∈ C.hot) :
    A (B.R e) = A (B.R (B.mate e)) + 2 * (i (C.point e) - j e) ∧
      2 ≤ i (C.point e) - j e ∧ (i (C.point e) - j e) % 2 = 0 := by
  have h := r.fixed _ (C.target hm he)
  rw [C.pickR] at h
  change A (B.R e) = 2*i (C.point e) - C.sign e at h
  rw [r.first e he]
  have := r.slots.range _ he
  have := r.slots.parity _ he
  have := C.sign_le e
  omega

end Assigned
end BAM.Board.Tint

namespace BAM.Board.Tint
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    {B : Board X Y E 2 3} {M : Finset X} {C : B.Tint M}
    {q w : E → E} {i : X → ℕ} {j : E → ℕ} {A : Y → ℕ} {f : E → ℕ} {n : ℕ}

structure Label (C : B.Tint M) (n : ℕ) (w : E → E) (A : Y → ℕ) (f : E → ℕ) : Prop where
  map : Set.BijOn w (C.shade 1) (C.shade 2)
  inj : Function.Injective A
  range : ∀ y, 1 ≤ A y ∧ A y ≤ n
  med : ∀ e, C.d e = 0 → f e = n + A (B.R e)
  hi : ∀ e, C.d e = 1 → f e = 3*n + 1 - A (B.R e)
  lo : ∀ e, C.d e = 1 → f (w e) = n + 1 - A (B.R e)

theorem mem_shade {c : Fin 3} {e : E} : e ∈ C.shade c ↔ C.d e = c := by simp [shade]

theorem label [Nonempty E] (r : C.Assigned q i j A) (hq : Set.BijOn q C.hot C.cold)
    (hw : Set.BijOn w (C.shade 1) (C.shade 2)) :
    ∃ f, C.Label (Fintype.card Y) w A f := by
  let n := Fintype.card Y
  let p := Function.invFunOn w (C.shade 1)
  let f (e : E) := if C.d e = 0 then n + A (B.R e)
    else if C.d e = 1 then 3*n + 1 - A (B.R e)
    else n + 1 - A (B.R (p e))
  refine ⟨f,hw,r.inj hq,r.bounds hq,?_,?_,?_⟩
  · intro e he
    simp [f,he,n]
  · intro e he
    simp [f,he,n]
  · intro e he
    have h : e ∈ C.shade 1 := mem_shade.mpr he
    have h2 : C.d (w e) = 2 := mem_shade.mp (hw.mapsTo h)
    have hp : p (w e) = e := hw.injOn.leftInvOn_invFunOn h
    simp [f,h2,hp,n]

namespace Label
variable (h : C.Label n w A f)
include h

theorem split (e : E) :
    C.d e = 0 ∨ C.d e = 1 ∨ ∃ a, C.d a = 1 ∧ e = w a := by
  by_cases hu : C.d e = 0 ∨ C.d e = 1
  · tauto
  have h2 : C.d e = 2 := by omega
  obtain ⟨a,ha,he⟩ := h.map.surjOn (mem_shade.mpr h2)
  exact .inr (.inr ⟨a,mem_shade.mp ha,he.symm⟩)

theorem band (e : E) :
    1 ≤ f e ∧ f e ≤ 3*n ∧
    (C.d e = 0 ↔ n < f e ∧ f e ≤ 2*n) ∧ (C.d e = 1 ↔ 2*n < f e) := by
  have := h.range (B.R e)
  rcases h.split e with hu|hu|⟨a,ha,rfl⟩
  · rw [h.med e hu]; omega
  · rw [h.hi e hu]; omega
  · have := h.range (B.R a)
    have : C.d (w a) = 2 := mem_shade.mp (h.map.mapsTo (mem_shade.mpr ha))
    rw [h.lo a ha]; omega

theorem unique : Function.Injective f := by
  intro e a he
  have hue := h.band e
  have hua := h.band a
  have hb := h.range (B.R e)
  have hc := h.range (B.R a)
  rcases h.split e with hu|hu|⟨b,hb',rfl⟩
  · have h0 : C.d a = 0 := by omega
    rw [h.med e hu,h.med a h0] at he
    exact C.bij.1 (Prod.ext (h.inj (show A (B.R e) = A (B.R a) by omega)) (hu.trans h0.symm))
  · have h1 : C.d a = 1 := by omega
    rw [h.hi e hu,h.hi a h1] at he
    exact C.bij.1 (Prod.ext (h.inj (show A (B.R e) = A (B.R a) by omega)) (hu.trans h1.symm))
  · have : C.d (w b) = 2 := mem_shade.mp (h.map.mapsTo (mem_shade.mpr hb'))
    have h2 : C.d a = 2 := by omega
    obtain ⟨c,hc',rfl⟩ := h.map.surjOn (mem_shade.mpr h2)
    have h1 := mem_shade.mp hc'
    rw [h.lo b hb',h.lo c h1] at he
    have := h.range (B.R b)
    have := h.range (B.R c)
    exact congrArg w (C.bij.1 (Prod.ext (h.inj (show A (B.R b) = A (B.R c) by omega))
      (hb'.trans h1.symm)))

theorem vertex (y : Y) :
    ∃ e, B.R e = y ∧ 1 ≤ f e ∧ (∑ i with B.R i = y, f i) = 4*n + 1 + f e := by
  have hy (d : Fin 3) : ∃ i, B.R i = y ∧ C.d i = d := by
    obtain ⟨e,he⟩ := C.bij.2 (y,d)
    exact ⟨e,congrArg Prod.fst he,congrArg Prod.snd he⟩
  obtain ⟨a,ha,ua⟩ := hy 0
  obtain ⟨b,hb,ub⟩ := hy 1
  obtain ⟨c,hc,uc⟩ := hy 2
  have ab : a ≠ b := fun e => by subst b; omega
  have ac : a ≠ c := fun e => by subst c; omega
  have bc : b ≠ c := fun e => by subst c; omega
  have eq : (univ.filter (fun e => B.R e = y)) = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> simp [ha,hb,hc]
    · rw [B.right_deg]
      simp [ab,ac,bc]
  refine ⟨c,hc,(h.band c).1,?_⟩
  rw [eq,sum_insert (by simp [ab,ac]),sum_pair bc,h.med a ua,h.hi b ub,ha,hb]
  have := h.range y
  omega

theorem vertices : Function.Injective (fun y => ∑ i with B.R i = y, f i) := by
  intro y z eq
  obtain ⟨a,ha,_,u⟩ := h.vertex y
  obtain ⟨b,hb,_,v⟩ := h.vertex z
  dsimp only at eq
  exact ha.symm.trans ((congrArg B.R (h.unique (show f a = f b by omega))).trans hb)

end Label
end BAM.Board.Tint

namespace BAM.Board.Tint
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    {B : Board X Y E 2 3} {M : Finset X} {C : B.Tint M}
    {q w : E → E} {i : X → ℕ} {j : E → ℕ} {A : Y → ℕ} {f : E → ℕ} {n : ℕ}

theorem row_cases (hq : Set.BijOn q C.hot C.cold) (x : X) :
    x ∈ M ∨ (∃ e ∈ C.shade 1 \ C.hot, B.L e = x) ∨
      (∃ e ∈ C.hot, B.L e = x) ∨ (∃ e ∈ C.hot, B.L (q e) = x) := by
  obtain ⟨a,_,_,rfl,_⟩ := B.exists_two x
  by_cases hx : B.L a ∈ M
  · exact Or.inl hx
  right
  have hh (e : E) (he : B.L e = B.L a) (h : C.d e = 1) :
      (∃ e ∈ C.shade 1 \ C.hot, B.L e = B.L a) ∨ (∃ e ∈ C.hot, B.L e = B.L a) ∨
        ∃ e ∈ C.hot, B.L (q e) = B.L a := by
    by_cases ht : e ∈ C.hot
    · exact .inr (.inl ⟨e,ht,he⟩)
    · exact .inl ⟨e,mem_sdiff.mpr ⟨mem_shade.mpr h,ht⟩,he⟩
  by_cases u : C.d a = 1
  · exact hh _ rfl u
  by_cases v : C.d (B.mate a) = 1
  · exact hh _ (B.mateL a) v
  have hne := C.mono a
  rw [C.marks] at hx
  have hc : a ∈ C.cold ∨ B.mate a ∈ C.cold := by
    rw [C.mem_cold,C.mem_cold,B.mate_inv]
    omega
  right; right
  rcases hc with hc|hc
  · obtain ⟨e,he,eq⟩ := hq.surjOn hc
    exact ⟨e,he,congrArg B.L eq⟩
  · obtain ⟨e,he,eq⟩ := hq.surjOn hc
    exact ⟨e,he,(congrArg B.L eq).trans (B.mateL a)⟩

inductive Row (C : B.Tint M) (q : E → E) (i : X → ℕ) (j : E → ℕ)
    (A : Y → ℕ) (n : ℕ) (x : X) (s : ℕ) : Prop
| closed (h : x ∈ M) (eq : s + 1 = 2*n + 4*i x)
| middle (e : E) (h : C.d e = 1) (he : B.L e = x) (eq : s + 2*A (B.R e) = 4*n + 2)
| first (e : E) (h : e ∈ C.hot) (he : B.L e = x) (eq : s + 2*(i (C.point e) - j e) = 4*n + 1)
| last (e : E) (h : e ∈ C.hot) (he : B.L (q e) = x)
    (eq : s + 2*(i (C.point e) - j e) = 2*n ∨ s + 2*(i (C.point e) - j e) = 2*n + 2)

theorem row_sum (hm : B.MaxMatch M) (hq : Set.BijOn q C.hot C.cold)
    (r : C.Assigned q i j A) (h : C.Label n w A f)
    (hw : ∀ e ∈ C.hot, w e = q e) (ht : ∀ e ∈ C.shade 1 \ C.hot, w e = B.mate e) (x : X) :
    C.Row q i j A n x (∑ e with B.L e = x, f e) := by
  have hs (e : E) (he : B.L e = x) : (∑ i with B.L i = x, f i) = f e + f (B.mate e) := by
    rw [← he,B.pair_mate,sum_pair (B.mate_ne e).symm]
  rcases row_cases hq x with hx|⟨e,he,hx⟩|⟨e,he,hx⟩|⟨e,he,hx⟩
  · obtain ⟨e,_,_,hl,_⟩ := B.exists_two x
    have hmem : B.L e ∈ M := hl.symm ▸ hx
    obtain ⟨u,v⟩ := (C.marks e).mp hmem
    apply Row.closed hx
    rw [hs e hl,h.med e u,h.med _ v]
    have := r.match_sum hmem
    rw [hl] at this
    omega
  · have hu := (C.liveH.mp he).1
    apply Row.middle e hu hx
    rw [hs e hx,h.hi e hu,← ht e he,h.lo e hu]
    have := h.range (B.R e)
    omega
  · obtain ⟨u,v⟩ := C.mem_hot.mp he
    apply Row.first e he hx
    rw [hs e hx,h.hi e u,h.med _ v]
    have := (r.step hm he).1
    have := h.range (B.R e)
    omega
  · have u := (C.mem_hot.mp he).1
    have v := (C.mem_cold.mp (hq.mapsTo he)).2
    apply Row.last e he hx
    have hl := h.lo e u
    rw [hw e he] at hl
    rw [hs _ hx,hl,h.med _ v]
    have := (r.step hm he).1
    have := h.range (B.R e)
    have := r.error_one he
    omega

end BAM.Board.Tint

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    {B : Board X Y E 2 3} {M : Finset X} {C : B.Tint M}
    {q w : E → E} {i : X → ℕ} {j : E → ℕ} {A : Y → ℕ} {f : E → ℕ}

namespace Tint

theorem Row.limit (hm : B.MaxMatch M) (r : C.Assigned q i j A)
    (h : C.Label (Fintype.card Y) w A f) {x : X} {s : ℕ}
    (a : C.Row q i j A (Fintype.card Y) x s) : s ≤ 4 * Fintype.card Y := by
  have := C.total
  cases a with
  | closed hx he => have := r.slots.bound _ hx; omega
  | middle e hx he hu => have := h.range (B.R e); omega
  | first e hx he hu => have := r.step hm hx; omega
  | last e hx he hu => have := r.step hm hx; omega

theorem Row.unique (hm : B.MaxMatch M) (r : C.Assigned q i j A)
    (h : C.Label (Fintype.card Y) w A f) {x z : X} {s : ℕ}
    (a : C.Row q i j A (Fintype.card Y) x s)
    (b : C.Row q i j A (Fintype.card Y) z s) : x = z := by
  have hn := C.total
  have ha {e : E} (he : e ∈ C.hot) :
      2 ≤ i (C.point e) - j e ∧ (i (C.point e) - j e) % 2 = 0 := (r.step hm he).2
  cases a with
  | closed hx he =>
    cases b with
    | closed hz hv => exact r.slots.inj hx hz (by omega)
    | middle g hz hg hv => omega
    | first g hz hg hv => have := ha hz; omega
    | last g hz hg hv => omega
  | middle e hx he hu =>
    have := h.range (B.R e)
    cases b with
    | closed hz hv => omega
    | middle g hz hg hv =>
      have hh := h.inj (show A (B.R e) = A (B.R g) by omega)
      have heg : e = g := C.bij.1 (Prod.ext hh (hx.trans hz.symm))
      exact he.symm.trans ((congrArg B.L heg).trans hg)
    | first g hz hg hv => omega
    | last g hz hg hv => have := ha hz; omega
  | first e hx he hu =>
    have h1 := ha hx
    cases b with
    | closed hz hv => omega
    | middle g hz hg hv => omega
    | first g hz hg hv =>
      have heg : e = g := r.slots.diff hx hz (by dsimp only; omega)
      exact he.symm.trans ((congrArg B.L heg).trans hg)
    | last g hz hg hv => omega
  | last e hx he hu =>
    have h1 := ha hx
    cases b with
    | closed hz hv => omega
    | middle g hz hg hv => have := h.range (B.R g); omega
    | first g hz hg hv => omega
    | last g hz hg hv =>
      have h2 := ha hz
      have heg : e = g := r.slots.diff hx hz (by dsimp only; omega)
      exact he.symm.trans ((congrArg (fun a => B.L (q a)) heg).trans hg)

end Tint

theorem cubic [Nonempty E] (B : Board X Y E 2 3) : B.Solved := by
  obtain ⟨M,hm⟩ := B.choose_match
  obtain ⟨C⟩ := hm.paint
  obtain ⟨q,hq⟩ := C.choose_partner
  obtain ⟨i,j,A,r⟩ := C.assign hm hq
  obtain ⟨w,hw,wh,wt⟩ := C.partner hq
  obtain ⟨f,h⟩ := Tint.label r hq hw
  have hr := Tint.row_sum hm hq r h wh wt
  refine ⟨f,bij_labels h.unique ?_,?_,h.vertices,?_⟩
  · intro e
    have := h.band e
    rw [B.card_right]
    omega
  · intro x z eq
    dsimp only at eq
    exact Tint.Row.unique hm r h (hr x) (eq.symm ▸ hr z)
  · intro x y
    obtain ⟨e,_,he,hy⟩ := h.vertex y
    have := Tint.Row.limit hm r h (hr x)
    omega

end BAM.Board

import Mathlib
import Conjectures.SampleCompression.TwoBlockPadding.Model

/-!
For a fixed active block, the observed holes suffice, even after padding.
When both blocks are possible, a single positive identifies the active
block. The remaining ambiguity concerns messages with only negatives.
-/

namespace PairHoles

open Finset
open scoped Classical

variable {X : Type} {r k : ℕ} {b : Bool} {S T : Sample X} {A : Finset X}

private def negSite (b : Bool) : X ↪ (Site X × Bool) :=
  ⟨fun x => ((b, x), false), by intro x y h; exact congrArg (fun p => p.1.2) h⟩

private def packet (b : Bool) (A : Finset X) : Sample X := A.map (negSite b)

private noncomputable def holes (b : Bool) (S : Sample X) : Finset X :=
  S.preimage (negSite b) (negSite b).injective.injOn

private theorem mem_holes {x : X} :
    x ∈ holes b S ↔ ((b, x), false) ∈ S :=
  mem_preimage (f := negSite b) (s := S) (hf := (negSite b).injective.injOn) (x := x)

private theorem size_packet (b : Bool) (A : Finset X) :
    (packet b A).card = A.card := card_map _

private theorem packet_sub : packet b A ⊆ S ↔ A ⊆ holes b S :=
  map_subset_iff_subset_preimage

private theorem keep (b : Bool) (S : Sample X) : packet b (holes b S) ⊆ S :=
  packet_sub.mpr (Subset.refl _)

private theorem own (b : Bool) (A : Finset X) : holes b (packet b A) = A :=
  preimage_map _ _

private theorem other {d : Bool} (ne : b ≠ d) (A : Finset X) :
    holes b (packet d A) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y, _, he⟩ := mem_map.mp (mem_holes.mp hx)
  exact ne (congrArg (fun p : Site X × Bool => p.1.1) he).symm

private theorem retained (st : T ⊆ S) (inc : packet b (holes b S) ⊆ T) :
    holes b T = holes b S :=
  Finset.Subset.antisymm (fun _ h => mem_holes.mpr (st (mem_holes.mp h))) (packet_sub.mp inc)

/-- A positive determines the unique possible active side. -/
private theorem active (fit : Fits (row b A) S) {d : Bool} {x : X}
    (hx : ((d, x), true) ∈ S) : d = b ∧ x ∉ A := by
  simpa [row] using fit (d, x) true hx

private theorem bounded (fit : Fits (row b A) S) (ha : A.card ≤ r) :
    (holes b S).card ≤ r := by
  refine (card_le_card (s := holes b S) (t := A) ?_).trans ha
  intro x hx
  simpa [row] using fit (b, x) false (mem_holes.mp hx)

private def Blank (S : Sample X) : Prop := ∀ p, (p, true) ∉ S

private theorem blank_sub (neg : Blank S) (st : T ⊆ S) : Blank T :=
  fun p hp => neg p (st hp)

private theorem blank_fit (neg : Blank S) : Fits (fun _ => false) S := by
  rintro p (_ | _) hp
  · rfl
  · exact (neg p hp).elim

private theorem fit_holes (pos : ∀ p, (p, true) ∈ S → row b (holes b S) p = true) :
    Fits (row b (holes b S)) S := by
  rintro ⟨d, x⟩ (_ | _) hx
  · by_cases hd : d = b
    · subst d
      simp [row, show x ∈ holes b S from mem_holes.mpr hx]
    · simp [row, hd]
  · exact pos _ hx

private theorem blank_row (neg : Blank S) (b : Bool) : Fits (row b (holes b S)) S :=
  fit_holes fun p h => (neg p h).elim

private theorem compress (fit : Fits (row b A) S) : Fits (row b (holes b S)) S := by
  apply fit_holes
  rintro ⟨d, x⟩ hx
  obtain ⟨hd, out⟩ := active fit hx
  have miss : x ∉ holes b S := by
    intro hx'
    exact out (by simpa [row] using fit (b, x) false (mem_holes.mp hx'))
  simp [row, hd, miss]

/-- For a known side, padding all the observed holes preserves their set. -/
theorem side_exact (b : Bool) (le : r ≤ k) : Exact (side r b (X := X)) k true := by
  refine ⟨fun T => row b (holes b T), ?_⟩
  rintro S ⟨_, ⟨A, ha, rfl⟩, fit⟩ large
  have cap := bounded fit ha
  obtain ⟨T, inc, st, count⟩ := exists_subsuperset_card_eq (keep b S)
    (by rw [size_packet]; exact cap.trans le) large
  refine ⟨T, mem_powersetCard.mpr ⟨st, count⟩, ?_⟩
  dsimp only
  rw [retained st inc]
  exact ⟨compress fit, fun _ => ⟨_, cap, rfl⟩⟩

private def Signal (b : Bool) (T : Sample X) : Prop := ∃ x, ((b, x), true) ∈ T

private theorem silent (fit : Fits (row b A) S) (noneSeen : ¬ Signal b S) : Blank S := by
  rintro ⟨d, x⟩ hx
  obtain ⟨hd, _⟩ := active fit hx
  subst d
  exact noneSeen ⟨x, hx⟩

private noncomputable def readKey (fallback : Sample X → Site X → Bool) (T : Sample X) :=
  if Signal false T then row false (holes false T)
  else if Signal true T then row true (holes true T)
  else fallback T

private theorem read_blank (fallback : Sample X → Site X → Bool) (neg : Blank T) :
    readKey fallback T = fallback T := by
  have off (d) : ¬ Signal d T := fun ⟨x, hx⟩ => neg (d, x) hx
  rw [readKey, ite_eq_right (off false), ite_eq_right (off true)]

private theorem read_packet (fallback : Sample X → Site X → Bool) (b : Bool) (A : Finset X) :
    readKey fallback (packet b A) = fallback (packet b A) := by
  apply read_blank
  intro p hp
  obtain ⟨x, _, he⟩ := mem_map.mp hp
  have : false = true := congrArg (fun z : Site X × Bool => z.2) he
  contradiction

private theorem read_positive (fallback : Sample X → Site X → Bool)
    (fit : Fits (row b A) S) (st : T ⊆ S) (inc : packet b (holes b S) ⊆ T)
    (msg : Signal b T) : readKey fallback T = row b (holes b S) := by
  rw [← retained st inc]
  cases b with
  | false => rw [readKey, ite_eq_left msg]
  | true =>
    have off : ¬ Signal false T := by
      rintro ⟨x, hx⟩
      have := (active fit (st hx)).1
      contradiction
    rw [readKey, ite_eq_right off, ite_eq_left msg]

/-- With one spare slot, a positive identifies the side even after padding. -/
private theorem tagged (fallback : Sample X → Site X → Bool)
    (fit : Fits (row b A) S) (msg : Signal b S) :
    ∃ M ⊆ S, M.card ≤ (holes b S).card + 1 ∧
      ∀ T, M ⊆ T → T ⊆ S → readKey fallback T = row b (holes b S) := by
  obtain ⟨x, hx⟩ := msg
  let m := ((b, x), true)
  refine ⟨insert m (packet b (holes b S)), insert_subset hx (keep b S), ?_, ?_⟩
  · simpa only [size_packet] using card_insert_le m (packet b (holes b S))
  · intro T inc st
    obtain ⟨hm, allIn⟩ := insert_subset_iff.mp inc
    exact read_positive fallback fit st allIn ⟨x, hm⟩

private theorem exact_with (proper : Bool) (fallback : Sample X → Site X → Bool)
    (h : r + 1 ≤ k)
    (zeros : ∀ (S : Sample X) (b : Bool), Blank S → (holes b S).card ≤ r → k ≤ S.card →
      ∃ T ∈ S.powersetCard k, Fits (fallback T) S ∧
        (proper = true → fallback T ∈ family r)) :
    Exact (family r (X := X)) k proper := by
  refine ⟨readKey fallback, ?_⟩
  rintro S ⟨_, ⟨b, A, ha, rfl⟩, fit⟩ large
  have cap := bounded fit ha
  by_cases pos : Signal b S
  · obtain ⟨M, sub, bound, ok⟩ := tagged fallback fit pos
    obtain ⟨T, inc, st, count⟩ := exists_subsuperset_card_eq sub (by omega : M.card ≤ k) large
    refine ⟨T, mem_powersetCard.mpr ⟨st, count⟩, ?_⟩
    rw [ok T inc st]
    exact ⟨compress fit, fun _ => ⟨b, _, cap, rfl⟩⟩
  · have neg := silent fit pos
    obtain ⟨T, ht, ok⟩ := zeros S b neg cap large
    refine ⟨T, ht, ?_⟩
    rw [read_blank fallback (blank_sub neg (mem_powersetCard.mp ht).1)]
    exact ok

/-- With arbitrary predictions, an all-negative sample needs no information. -/
theorem exact_any (h : r + 1 ≤ k) : Exact (family r (X := X)) k false := by
  refine exact_with false (fun _ _ => false) h ?_
  intro S _ neg _ large
  obtain ⟨T, sub, count⟩ := exists_subset_card_eq large
  exact ⟨T, mem_powersetCard.mpr ⟨sub, count⟩, blank_fit neg, by simp⟩

private theorem blank_count (neg : Blank T) :
    T.card ≤ (holes false T).card + (holes true T).card := by
  have sub : T ⊆ packet false (holes false T) ∪ packet true (holes true T) := by
    rintro ⟨⟨d, x⟩, (_ | _)⟩ hx
    · have mem : ((d, x), false) ∈ packet d (holes d T) :=
        mem_map.mpr ⟨x, mem_holes.mpr hx, rfl⟩
      cases d
      · exact mem_union_left _ mem
      · exact mem_union_right _ mem
    · exact (neg _ hx).elim
  simpa only [size_packet] using (card_le_card sub).trans (card_union_le _ _)

private noncomputable def fewer (r : ℕ) (T : Sample X) :=
  if (holes false T).card ≤ r then row false (holes false T) else row true (holes true T)

/-- At least 2r+1 negatives force more than r in the inactive block. -/
theorem exact_proper (h : 2 * r + 1 ≤ k) : Exact (family r (X := X)) k true := by
  refine exact_with true (fewer r) (by omega) ?_
  intro S b neg cap large
  obtain ⟨T, inc, st, count⟩ := exists_subsuperset_card_eq (keep b S)
    (by rw [size_packet]; omega : (packet b (holes b S)).card ≤ k) large
  have correct : fewer r T = row b (holes b S) := by
    have eq := retained st inc
    have capT : (holes b T).card ≤ r := by rw [eq]; exact cap
    have sum := blank_count (blank_sub neg st)
    cases b with
    | false => rw [fewer, ite_eq_left capT, eq]
    | true => rw [fewer, ite_eq_right (by omega), eq]
  refine ⟨T, mem_powersetCard.mpr ⟨st, count⟩, ?_⟩
  rw [correct]
  exact ⟨blank_row neg b, fun _ => ⟨b, _, cap, rfl⟩⟩

/-- At the short budget, the active block can use the entire message for
holes. This is the only positive-sample case that needs an untagged key. -/
private theorem short_with (proper : Bool) (fallback : Sample X → Site X → Bool)
    (h : r ≤ k)
    (full : ∀ (b : Bool) (D : Finset X), D.card = k → fallback (packet b D) = row b D)
    (zeros : ∀ (S : Sample X) (b : Bool), Blank S → (holes b S).card ≤ r →
      ∃ T ⊆ S, T.card ≤ k ∧ Fits (fallback T) S ∧
        (proper = true → fallback T ∈ family r)) :
    Short (family r (X := X)) k proper := by
  refine ⟨readKey fallback, ?_⟩
  rintro S ⟨_, ⟨b, A, ha, rfl⟩, fit⟩
  have cap := bounded fit ha
  by_cases pos : Signal b S
  · suffices ∃ T ⊆ S, T.card ≤ k ∧ readKey fallback T = row b (holes b S) by
      obtain ⟨T, sub, count, eq⟩ := this
      refine ⟨T, sub, count, ?_⟩
      rw [eq]
      exact ⟨compress fit, fun _ => ⟨b, _, cap, rfl⟩⟩
    by_cases tight : (holes b S).card = k
    · exact ⟨_, keep b S, (size_packet _ _).le.trans (cap.trans h),
        (read_packet fallback _ _).trans (full b _ tight)⟩
    · obtain ⟨M, sub, bound, ok⟩ := tagged fallback fit pos
      exact ⟨M, sub, by omega, ok M (Subset.refl _) sub⟩
  · have neg := silent fit pos
    obtain ⟨T, sub, count, ok⟩ := zeros S b neg cap
    refine ⟨T, sub, count, ?_⟩
    rw [read_blank fallback (blank_sub neg sub)]
    exact ok

private noncomputable def sparse (T : Sample X) :=
  if (holes false T).card ≠ 0 then row false (holes false T)
  else if (holes true T).card ≠ 0 then row true (holes true T)
  else fun _ => false

/-- Reserve the empty record for the everywhere-negative prediction. -/
theorem short_any (h : 0 < r) : Short (family r (X := X)) r false := by
  refine short_with false sparse le_rfl ?_ ?_
  · intro b D size
    have nz := ne_of_gt (show 0 < D.card by omega)
    cases b with
    | false => simp [sparse, own, nz]
    | true => simp [sparse, own, other (by decide : false ≠ true), nz]
  · intro S _ neg _
    refine ⟨∅, empty_subset _, by simp, ?_, by simp⟩
    simpa [sparse, holes] using blank_fit neg

/-- On an all-negative message, an empty record designates the whole left
block and a single left example designates the whole right block. A mixed
pair records one left hole. Longer pure records name their own block. -/
private noncomputable def shortRow (T : Sample X) :=
  if (holes false T).card = 0 then
    if (holes true T).card = 0 then row false ∅ else row true (holes true T)
  else if (holes false T).card = 1 ∧ (holes true T).card = 0 then row true ∅
  else row false (holes false T)

private theorem short_full (b : Bool) (D : Finset X) (h : 2 ≤ D.card) :
    shortRow (packet b D) = row b D := by
  have nz : D.card ≠ 0 := by omega
  have big : D.card ≠ 1 := by omega
  cases b with
  | false => simp [shortRow, own, nz, big]
  | true => simp [shortRow, own, other (by decide : false ≠ true), nz]

private theorem short_blank (h : 0 < r) (S : Sample X) (b : Bool) (cap : (holes b S).card ≤ r) :
    ∃ T ⊆ S, T.card ≤ max r 2 ∧ ∃ d : Bool, (holes d S).card ≤ r ∧
      shortRow T = row d (holes d S) := by
  by_cases left : (holes false S).card = 0
  · refine ⟨∅, empty_subset _, by simp, false, by omega, ?_⟩
    rw [card_eq_zero.mp left]
    simp [shortRow, holes]
  by_cases right : (holes true S).card = 0
  · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero left)
    refine ⟨packet false {x}, packet_sub.mpr (singleton_subset_iff.mpr hx),
      by rw [size_packet, card_singleton]; exact le_trans h (le_max_left _ _),
      true, by omega, ?_⟩
    simp [shortRow, own, other (by decide : true ≠ false), card_eq_zero.mp right]
  by_cases small : (holes true S).card ≤ r
  · refine ⟨_, keep true S, by rw [size_packet]; omega, true, small, ?_⟩
    simp [shortRow, own, other (by decide : false ≠ true), right]
  have bound : (holes false S).card ≤ r := by cases b <;> omega
  by_cases one : (holes false S).card = 1
  · obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero right)
    let z := ((true, y), false)
    let T := insert z (packet false (holes false S))
    have sub : T ⊆ S := insert_subset (mem_holes.mp hy) (keep false S)
    have eq : holes false T = holes false S :=
      retained sub (subset_insert _ _)
    have yes : y ∈ holes true T := mem_holes.mpr (mem_insert_self _ _)
    have nz : (holes true T).card ≠ 0 := ne_of_gt (card_pos.mpr ⟨y, yes⟩)
    refine ⟨T, sub, ?_, false, bound, ?_⟩
    · apply (card_insert_le _ _).trans
      rw [size_packet, one]
      exact le_max_right _ _
    · simp [shortRow, eq, nz, one]
  · exact ⟨_, keep false S, by rw [size_packet]; omega, false, bound,
      short_full _ _ (by omega)⟩

/-- Two slots suffice to disambiguate the one-hole case, even when r = 1. -/
theorem short_proper (h : 0 < r) : Short (family r (X := X)) (max r 2) true := by
  refine short_with true shortRow (le_max_left _ _) ?_ ?_
  · intro b D size
    exact short_full b D (by omega)
  · intro S b neg cap
    obtain ⟨T, sub, count, d, size, eq⟩ := short_blank h S b cap
    refine ⟨T, sub, count, ?_⟩
    rw [eq]
    exact ⟨blank_row neg d, fun _ => ⟨d, _, size, rfl⟩⟩

end PairHoles

/-!
Short proper compression with one retained example fails already on two
blocks of three points. All samples in the lower bound are negative.
-/

namespace PairHoles

open Finset
open scoped Classical

variable {X : Type}

private def zeroAt (b : Bool) (x : X) : Site X × Bool := ((b, x), false)

private theorem too_many {P E : Finset X} (large : 2 ≤ P.card) (small : E.card ≤ 1) :
    ¬ P ⊆ E := by
  intro sub
  have := card_le_card sub
  omega

variable [Fintype X]

private theorem spare (h : 3 ≤ Fintype.card X) {E : Finset X} (small : E.card ≤ 1) :
    2 ≤ (univ \ E).card := by
  rw [card_sdiff_of_subset (subset_univ E), card_univ]
  omega

/-- A property meeting every two-point set holds at least twice. -/
private theorem frequent (h : 3 ≤ Fintype.card X) {p : X → Prop} [DecidablePred p]
    (hit : ∀ P : Finset X, 2 ≤ P.card → ∃ x ∈ P, p x) :
    2 ≤ (univ.filter p).card := by
  by_contra! small
  obtain ⟨x, hx, px⟩ := hit _ (spare h (Nat.le_of_lt_succ small))
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, px⟩)

/-- Two negatives in block b force any proper prediction to use the
other block d. If neither the empty message nor a singleton in d can
work, some singleton in b has to make that prediction. -/
private theorem forced {g : Sample X → Site X → Bool}
    (cover : ∀ S, Realizes (family 1) S →
      ∃ T ⊆ S, T.card ≤ 1 ∧ Fits (g T) S ∧ (true = true → g T ∈ family 1))
    {b d : Bool} (ne : b ≠ d) {P Q : Finset X} (large : 2 ≤ P.card) (small : Q.card ≤ 1)
    (emptyFails : ¬ (P ⊆ blank (g ∅) b ∧ Q ⊆ blank (g ∅) d))
    (ownFails : ∀ y ∈ Q, ¬ P ⊆ blank (g {zeroAt d y}) b) :
    ∃ x ∈ P, (blank (g {zeroAt b x}) d).card ≤ 1 ∧ Q ⊆ blank (g {zeroAt b x}) d := by
  let S := P.image (zeroAt b) ∪ Q.image (zeroAt d)
  have real : Realizes (family 1) S := by
    refine ⟨row d Q, ⟨d, Q, small, rfl⟩, ?_⟩
    intro p a hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨x, _, he⟩ := mem_image.mp hp
      unfold zeroAt at he
      cases he
      simp [row, ne]
    · obtain ⟨x, hx, he⟩ := mem_image.mp hp
      unfold zeroAt at he
      cases he
      simp [row, hx]
  obtain ⟨T, sub, size, fit, proper⟩ := cover S real
  have fitsP : P ⊆ blank (g T) b := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, fit (b, x) false (mem_union_left _ (mem_image_of_mem _ hx))⟩
  have fitsQ : Q ⊆ blank (g T) d := fun y hy =>
    mem_filter.mpr ⟨mem_univ _, fit (d, y) false (mem_union_right _ (mem_image_of_mem _ hy))⟩
  have cap : (blank (g T) d).card ≤ 1 := by
    obtain ⟨c, hc⟩ := few_blanks (proper rfl)
    have two : ∀ i j k : Bool, i ≠ j → k = i ∨ k = j := by decide
    rcases two b d c ne with rfl | rfl
    · exact (too_many large hc fitsP).elim
    · exact hc
  have nz : T.card ≠ 0 := by
    intro ht
    have eq := card_eq_zero.mp ht
    subst T
    exact emptyFails ⟨fitsP, fitsQ⟩
  obtain ⟨z, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  rcases mem_union.mp (sub (mem_singleton_self z)) with hz | hz
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨x, hx, cap, fitsQ⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact (ownFails y hy fitsP).elim

/-- Variable length, including the empty record, still cannot suffice. -/
theorem no_short_one (h : 3 ≤ Fintype.card X) :
    ¬ Short (family 1 (X := X)) 1 true := by
  rintro ⟨g, cover⟩
  obtain ⟨_, sub, _, _, proper⟩ :=
    cover ∅ ⟨_, ⟨false, ∅, by simp, rfl⟩, by simp [Fits]⟩
  have emptyProper : g ∅ ∈ family 1 := by
    simpa only [subset_empty.mp sub] using proper rfl
  obtain ⟨a, cap⟩ := few_blanks emptyProper
  let b := !a
  have ne : a ≠ b := by cases a <;> decide
  -- Find an a-singleton which, unlike the empty key, predicts in block b.
  obtain ⟨x, hx, bx, _⟩ := forced cover ne (spare h cap) (Q := ∅) (by simp)
    (fun he => too_many (spare h cap) cap he.1) (by simp)
  have miss : x ∉ blank (g ∅) a := (mem_sdiff.mp hx).2
  -- Forcing x along with two b-points requires some b-key to predict in a.
  let p := fun y : X => (blank (g {zeroAt b y}) a).card ≤ 1
  have many : 2 ≤ (univ.filter p).card := by
    apply frequent h (p := p)
    intro P large
    obtain ⟨y, hy, good, _⟩ := forced cover ne.symm large (Q := {x}) (by simp)
      (fun he => miss (he.2 (mem_singleton_self _))) (by
        intro z hz
        obtain rfl := mem_singleton.mp hz
        exact too_many large bx)
    exact ⟨y, hy, good⟩
  obtain ⟨y, hy, z, hz, diff⟩ := one_lt_card.mp many
  -- For each such b-key, almost every a-key must name its particular hole.
  let names := fun (t u : X) => (blank (g {zeroAt a u}) b).card ≤ 1 ∧
    t ∈ blank (g {zeroAt a u}) b
  have names_hit (t : X) (ht : p t) (P : Finset X) (large : 2 ≤ P.card) :
      ∃ u ∈ P, names t u := by
    obtain ⟨u, hu, bound, hole⟩ := forced cover ne large (Q := {t}) (by simp)
      (fun he => too_many large cap he.1) (by
        intro w hw
        obtain rfl := mem_singleton.mp hw
        exact too_many large ht)
    exact ⟨u, hu, bound, hole (mem_singleton_self _)⟩
  obtain ⟨u, hu, _, hzu⟩ := names_hit z (mem_filter.mp hz).2 _
    (frequent h (names_hit y (mem_filter.mp hy).2))
  have hyu : names y u := (mem_filter.mp hu).2
  exact diff (card_le_one_iff.mp hyu.1 hyu.2 hzu)

end PairHoles

import Mathlib

/- Mass lemma from PI8d by ushuaia05, Goldbach-Proofs contributors,
   Apache-2.0. Source SHA256 869e24e1b9ee663178d2072421d2c725069369566f596092f57ce0aeba17faa0. -/
namespace SCPI8H3Mass
open scoped Classical

lemma mass {A Y : Type} [Fintype A] (C : Finset A) (M : Finset Y)
    (ok : Y → A → Prop) (w : Y → A → ℝ)
    (hn : ∀ U h, 0 ≤ w U h) (hs : ∀ U, ∑ h, w U h = 1)
    (hr : ∀ h ∈ C, (1:ℝ) ≤ ∑ U ∈ M, if ok U h then w U h else 0) :
    C.card ≤ M.card ∧
    (M.card ≤ C.card → ∀ U ∈ M, ∀ h, 0 < w U h → h ∈ C ∧ ok U h) := by
  let t (U : Y) (h : A) : ℝ := if h ∈ C ∧ ok U h then w U h else 0
  have htw (U : Y) (h : A) : t U h ≤ w U h := by
    unfold t
    split
    · exact le_rfl
    · exact hn U h
  have hcol (U : Y) (_ : U ∈ M) : (∑ h, t U h) ≤ 1 :=
    (Finset.sum_le_sum fun h _ => htw U h).trans_eq (hs U)
  have hrow : (C.card : ℝ) ≤ ∑ U ∈ M, ∑ h, t U h := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ C, (1 : ℝ) := by simp
      _ ≤ ∑ h ∈ C, ∑ U ∈ M, t U h := Finset.sum_le_sum fun h hh => by
        simpa [t, hh] using hr h hh
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun h _ _ =>
        Finset.sum_nonneg fun U _ => by
          unfold t
          split
          · exact hn U h
          · exact le_rfl
  have htotal := Finset.sum_le_sum hcol
  have hc : (C.card : ℝ) ≤ M.card := by simpa using hrow.trans htotal
  refine ⟨by exact_mod_cast hc, ?_⟩
  intro hsize U hU h hh
  have hrev : (M.card : ℝ) ≤ C.card := by exact_mod_cast hsize
  have heq := htotal.antisymm (by simpa using hrev.trans hrow)
  have heqU := (Finset.sum_eq_sum_iff_of_le hcol).mp heq U hU
  have hsum : (∑ a, t U a) = ∑ a, w U a := heqU.trans (hs U).symm
  have ht := (Finset.sum_eq_sum_iff_of_le (fun a _ => htw U a)).mp hsum h (Finset.mem_univ _)
  by_contra hbad
  exact hh.ne (by simpa [t, hbad] using ht)
end SCPI8H3Mass
namespace SCPI8H3
open Finset
open scoped Classical
noncomputable section
abbrev Y (X : Type) := Finset (X × Bool)
abbrev F (X : Type) := X → Bool
abbrev Table (X : Type) := Y X → F X → ℝ
variable {X : Type} [Fintype X]
abbrev fit (s : Y X) (h : F X) := ∀ z ∈ s, h z.1 = z.2
abbrev realS (H : Set (F X)) (s : Y X) := ∃ h ∈ H, fit s h
def score (k : ℕ) (w : Table X) (s : Y X) :=
  ∑ V ∈ s.powerset.filter (fun V => V.card ≤ k),
    ∑ h, if fit s h then w V h else 0
def W (H : Set (F X)) (k : ℕ) (w : Table X) :=
  (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
    ∀ s, realS H s → (1:ℝ) ≤ score k w s
def tight (H : Set (F X)) (k : ℕ) (s : Y X) :=
  realS H s ∧ ∀ w, W H k w → score k w s = 1
def live (H : Set (F X)) (k : ℕ) (U : Y X) (h : F X) :=
  ∃ w, W H k w ∧ 0 < w U h
def origin (H : Set (F X)) (k : ℕ) (c : Y X) (h : F X) :=
  ∃ U ⊆ c, U.card ≤ k ∧ live H k U h
def legal (H : Set (F X)) (k : ℕ) (t : Y X) (g : F X) :=
  fit t g ∧ ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, live H k U h ∧
    ∀ x, (∀ b : Bool, (x,b) ∉ t) → g x = h x
def solves (H : Set (F X)) (r M : ℕ) (L : Y X → F X → Prop) :=
  ∃ D : Y X → F X,
    (∀ t, realS H t → t.card = r → L t (D t)) ∧
    ∀ s, realS H s → M ≤ s.card → ∃ t ⊆ s, t.card = r ∧ fit s (D t)
def pos (h : F X) := univ.filter (fun x => h x = true)

variable {H : Set (F X)} {k : ℕ} {U s : Y X} {h g : F X}
omit [Fintype X] in
theorem subreal (hs : realS H s) (hu : U ⊆ s) : realS H U := by
  obtain ⟨a,ha,hf⟩ := hs
  exact ⟨a,ha,fun z hz => hf z (hu hz)⟩

omit [Fintype X] in
theorem consistent (hs : realS H s) {x : X} {a b : Bool}
    (ha : (x,a) ∈ s) (hb : (x,b) ∈ s) : a = b := by
  obtain ⟨f,_,hf⟩ := hs
  exact (hf (x,a) ha).symm.trans (hf (x,b) hb)

theorem pickLive (hs : realS H s) (ww : ∃ w, W H k w) :
    ∃ U ⊆ s, U.card ≤ k ∧ ∃ h, live H k U h ∧ fit s h := by
  obtain ⟨w, hw⟩ := ww
  by_contra! none
  have le := hw.2.2 s hs
  have z : score k w s = 0 := by
    apply sum_eq_zero
    intro t ht
    obtain ⟨hu,hk⟩ := mem_filter.mp ht
    apply sum_eq_zero
    intro g _
    split
    next hg =>
      exact le_antisymm (le_of_not_gt fun p =>
        none t (mem_powerset.mp hu) hk g ⟨w,hw,p⟩ hg) (hw.1 t g)
    next => rfl
  linarith
end
end SCPI8H3
namespace SCPI8H3
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (F X)} {k r : ℕ}

def fill (t : Y X) (h : F X) : F X := fun x =>
  if (x,true) ∈ t then true else if (x,false) ∈ t then false else h x

omit [Fintype X] in
theorem fill_fit {t : Y X} (ht : realS H t) (g : F X) : fit t (fill t g) := by
  rintro ⟨x,_|_⟩ hx
  · have n : (x,true) ∉ t := fun h => Bool.false_ne_true (consistent ht hx h)
    simp [fill,n,hx]
  · simp [fill,hx]

def errorSet (s : Y X) (h : F X) := s.filter fun z => h z.1 ≠ z.2
def stable (H : Set (F X)) (c : Y X → Y X) :=
  ∀ s, realS H s → c s ⊆ s ∧ ∀ t, c s ⊆ t → t ⊆ s → c t = c s

/-- Free and list decoders use the same core and the same padding step.
    The second conclusion only asks for an origin at each core. -/
theorem liftRepair (k : ℕ) (c : Y X → Y X) (b : Y X → F X)
    (st : stable H c)
    (limit : ∀ s, realS H s → (c s ∪ errorSet s (b (c s))).card ≤ r) :
    solves H r (r+1) fit ∧
    ((∀ t, realS H t → t.card = r → origin H k (c t) (b (c t))) →
      solves H r (r+1) (legal H k)) := by
  let D (t : Y X) := fill t (b (c t))
  have cov (s : Y X) (hs : realS H s) (len : r+1 ≤ s.card) :
      ∃ t ⊆ s, t.card = r ∧ fit s (D t) := by
    have sub : c s ∪ errorSet s (b (c s)) ⊆ s :=
      union_subset (st s hs).1 (filter_subset _ _)
    obtain ⟨t,inc,ts,ct⟩ := exists_subsuperset_card_eq sub (limit s hs) (by omega)
    have ct' := (st s hs).2 t (Subset.trans subset_union_left inc) ts
    refine ⟨t,ts,ct,?_⟩
    rintro ⟨x,y⟩ hz
    by_cases ht : (x,y) ∈ t
    · exact fill_fit (subreal hs ts) _ _ ht
    have out (a : Bool) : (x,a) ∉ t := by
      intro ha
      have e := consistent hs (ts ha) hz
      exact ht (e ▸ ha)
    have eq : b (c s) x = y := by
      by_contra ne
      exact ht (inc (mem_union_right _ (mem_filter.mpr ⟨hz,ne⟩)))
    simp [D,fill,out,ct',eq]
  refine ⟨⟨D,fun t ht _ => fill_fit ht _,cov⟩,fun src => ⟨D,?_,cov⟩⟩
  intro t ht len
  obtain ⟨U,hu,uk,hp⟩ := src t ht len
  refine ⟨fill_fit ht _,U,hu.trans (st t ht).1,uk,b (c t),hp,?_⟩
  intro x hx
  simp [D,fill,hx]

def positives (s : Y X) := s.filter fun z => z.2 = true
omit [Fintype X] in
theorem posStable (H : Set (F X)) : stable H positives := by
  intro s _
  refine ⟨filter_subset _ _,fun t ht ts => Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨ts (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  · intro z hz
    exact mem_filter.mpr ⟨ht hz,(mem_filter.mp hz).2⟩

theorem positiveRepair {s : Y X} {g : F X} (hs : realS H s)
    (hf : fit (positives s) g) :
    (positives s ∪ errorSet s g).card ≤ (pos g).card := by
  apply card_le_card_of_injOn (fun z => z.1)
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hz with hp|he
    · exact (hf _ hp).trans (mem_filter.mp hp).2
    · have ne := (mem_filter.mp he).2
      cases e : g z.1
      · have htrue : z.2 = true := by cases a : z.2 <;> simp_all
        have h := hf z (mem_filter.mpr ⟨(mem_filter.mp he).1,htrue⟩)
        exact False.elim (ne h)
      · rfl
  · have sub : positives s ∪ errorSet s g ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
    rintro ⟨x,a⟩ ha ⟨y,b⟩ hb e
    change x = y at e
    subst y
    exact Prod.ext rfl (consistent hs (sub ha) (sub hb))

/-- A sparse viable output on each positive-only core suffices, without
    requiring a single prescribed witness table or a proper decoder. -/
theorem sparseLists (rich : ∀ p : Y X, realS H p → positives p = p →
    ∃ g, origin H k p g ∧ fit p g ∧ (pos g).card ≤ r) :
    solves H r (r+1) (legal H k) := by
  have picks (p : Y X) : ∃ g, realS H p → positives p = p →
      origin H k p g ∧ fit p g ∧ (pos g).card ≤ r := by
    by_cases h : realS H p ∧ positives p = p
    · obtain ⟨g,hg⟩ := rich p h.1 h.2
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨fun _ => false,fun a b => (h ⟨a,b⟩).elim⟩
  choose b hb using picks
  have key (s : Y X) (hs : realS H s) :=
    hb (positives s) (subreal hs (posStable H s hs).1)
      ((posStable H s hs).2 _ (Subset.refl _) (posStable H s hs).1)
  have lim (s : Y X) (hs : realS H s) :=
    (positiveRepair hs (key s hs).2.1).trans (key s hs).2.2
  exact (liftRepair k positives b (posStable H) lim).2 (fun t ht _ => (key t ht).1)

end
end SCPI8H3
namespace SCPI8H3
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (F X)} {k r : ℕ}

def messages (H : Set (F X)) (k : ℕ) :=
  univ.filter (fun U : Y X => realS H U ∧ U.card ≤ k)

/-- Full graphs turn PI8d's mass inequality into a saturation criterion
    for an arbitrary class and all realizable messages up to k. -/
theorem saturation (w : Table X) (hw : W H k w) :
    H.toFinset.card ≤ (messages H k).card ∧
    ((messages H k).card ≤ H.toFinset.card →
      ∀ U ∈ messages H k, ∀ h, 0 < w U h → h ∈ H ∧ fit U h) := by
  have cover (h : F X) (hh : h ∈ H.toFinset) :
      (1:ℝ) ≤ ∑ U ∈ messages H k, @ite ℝ (fit U h) (Classical.propDecidable _) (w U h) 0 := by
    let s : Y X := univ.image (fun x : X => (x,h x))
    have hf : fit s h := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      rfl
    have hs : realS H s := ⟨h,Set.mem_toFinset.mp hh,hf⟩
    have uniq (g : F X) (hg : fit s g) : g = h := by
      funext x
      exact hg (x,h x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
    let L := s.powerset.filter fun U => U.card ≤ k
    have sub : L ⊆ messages H k := by
      intro U hu
      obtain ⟨h1,h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_univ _,subreal hs (mem_powerset.mp h1),h2⟩
    refine (hw.2.2 s hs).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun U _ _ => by
      split
      · exact hw.1 U h
      · exact le_rfl))
    apply sum_le_sum
    intro U hu
    have fU : fit U h := fun z hz => hf z (mem_powerset.mp (mem_filter.mp hu).1 hz)
    rw [ite_eq_left fU,sum_eq_single_of_mem h (mem_univ _)]
    · rw [ite_eq_left hf]
    · exact fun g _ ne => ite_eq_right (fun hg => ne (uniq _ hg))
  have ans := SCPI8H3Mass.mass H.toFinset (messages H k) fit w hw.1 hw.2.1 cover
  exact ⟨ans.1,fun he U hu h hp =>
    ⟨Set.mem_toFinset.mp (ans.2 he U hu h hp).1,(ans.2 he U hu h hp).2⟩⟩

theorem saturatedSparse (ww : ∃ w, W H k w)
    (sat : (messages H k).card ≤ H.toFinset.card)
    (sparse : ∀ h ∈ H, (pos h).card ≤ r) :
    solves H r (r+1) (legal H k) := by
  apply sparseLists
  intro p hp _
  obtain ⟨U,up,uk,h,⟨w,hw,src⟩,fitp⟩ := pickLive hp ww
  have mu : U ∈ messages H k := mem_filter.mpr ⟨mem_univ _,subreal hp up,uk⟩
  have hc := ((saturation w hw).2 sat U mu h src).1
  exact ⟨h,⟨U,up,uk,w,hw,src⟩,fitp,sparse h hc⟩

end
end SCPI8H3

set_option maxHeartbeats 1800000 in
theorem Conjectures.SampleCompression.SaturatedSparseDecoding : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k r : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
        ∑ h, if fit s h then w V h else 0
    let W := fun (l : ℕ) (w : Y → F → ℝ) =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, realS s → (1:ℝ) ≤ score l w s
    let live := fun (U : Y) (h : F) => ∃ w, W k w ∧ 0 < w U h
    let legal := fun (t : Y) (g : F) => fit t g ∧
      ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, live U h ∧
        ∀ x, (∀ b : Bool, (x,b) ∉ t) → g x = h x
    let solves := fun L : Y → F → Prop => ∃ D : Y → F,
      (∀ t, realS t → t.card = r → L t (D t)) ∧
      ∀ s, realS s → r+1 ≤ s.card → ∃ t ⊆ s, t.card = r ∧ fit s (D t)
    let M := Finset.univ.filter fun U : Y => realS U ∧ U.card ≤ k
    (∃ w, W k w) → H.toFinset.card ≤ M.card ∧
      (M.card ≤ H.toFinset.card →
        (∀ w, W k w → ∀ U ∈ M, ∀ h, 0 < w U h → h ∈ H ∧ fit U h) ∧
        ((∀ h ∈ H, (Finset.univ.filter fun x => h x = true).card ≤ r) → solves legal))) := by
  classical
  intro X ix H k r
  dsimp only
  rintro ⟨w,hw⟩
  refine ⟨(SCPI8H3.saturation (H:=H) (k:=k) w hw).1,fun sat => ⟨?_,?_⟩⟩
  · intro v hv
    exact (SCPI8H3.saturation (H:=H) (k:=k) v hv).2 sat
  · exact SCPI8H3.saturatedSparse (H:=H) (k:=k) (r:=r) ⟨w,hw⟩ sat

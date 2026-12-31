import Mathlib

namespace SCPI8G2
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
end SCPI8G2
namespace SCPI8G2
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

end
end SCPI8G2
namespace SCPI8G2
open Finset
open scoped Classical
noncomputable section
lemma uCard {X : Type} {s t : Y X} (h : s ⊆ t) : (t ∪ s).card ≤ t.card :=
  card_le_card (union_subset (Subset.refl _) h)

variable {X : Type} [Fintype X] [LinearOrder X] {H : Set (F X)} {r : ℕ}

def past (u : Y X) (x : X) := u.filter fun z => z.1 < x
def play (p : Y X → F X) (u : Y X) : F X := fun x => p (past u x) x
def history (p : Y X → F X) (s u : Y X) :=
  ∀ z, z ∈ u ↔ z ∈ s ∧ play p u z.1 ≠ z.2

omit [Fintype X] in
theorem existsHistory (p : Y X → F X) (s : Y X) : ∃ u, history p s u := by
  refine Finset.strongInductionOn s ?_
  · intro s ih
    by_cases ne : s.Nonempty
    · obtain ⟨a,ha,ma⟩ := exists_max_image s Prod.fst ne
      obtain ⟨u,hu⟩ := ih (s.erase a) (erase_ssubset ha)
      let v := if play p u a.1 ≠ a.2 then insert a u else u
      have eq (z : X × Bool) (hz : z ∈ s) : play p v z.1 = play p u z.1 := by
        have same : past v z.1 = past u z.1 := by
          ext y
          simp only [past,mem_filter]
          by_cases e : y = a
          · subst y
            simp [not_lt.mpr (ma z hz)]
          · unfold v
            split <;> simp [e]
        simp only [play,same]
      refine ⟨v,fun z => ?_⟩
      by_cases e : z = a
      · subst z
        rw [eq _ ha]
        have hnot : a ∉ u := fun h => (mem_erase.mp ((hu a).mp h).1).1 rfl
        unfold v
        split <;> simp_all
      · have ev : z ∈ v ↔ z ∈ u := by unfold v; split <;> simp [e]
        rw [ev,hu,mem_erase]
        by_cases hz : z ∈ s
        · rw [eq z hz]
          simp [e]
        · simp [hz]
    · have he := not_nonempty_iff_eq_empty.mp ne
      exact ⟨∅,by simp [history,he]⟩

theorem uniqueHistory {p : Y X → F X} {s u v : Y X}
    (hu : history p s u) (hv : history p s v) : u = v := by
  have agree (x : X) : ∀ b, (x,b) ∈ u ↔ (x,b) ∈ v := by
    refine (inferInstance : WellFoundedLT X).induction (motive:=fun i => ∀ b, (i,b) ∈ u ↔ (i,b) ∈ v) x ?_
    · intro x ih
      have same : past u x = past v x := by
        ext ⟨y,b⟩
        simp only [past,mem_filter]
        by_cases lt : y < x
        · rw [ih y lt b]
        · simp [lt]
      intro b
      rw [hu,hv]
      simp only [play,same]
  ext ⟨x,b⟩
  exact agree x b

def core (p : Y X → F X) (s : Y X) := (existsHistory p s).choose
theorem replay (p : Y X → F X) (H : Set (F X)) : stable H (core p) := by
  intro s _
  have h : history p s (core p s) := (existsHistory p s).choose_spec
  refine ⟨fun z hz => ((h z).mp hz).1, ?_⟩
  intro t inc sub
  apply uniqueHistory (p:=p) (s:=t) (existsHistory p t).choose_spec
  intro z
  exact ⟨fun hz => ⟨inc hz, ((h z).mp hz).2⟩,
    fun hz => (h z).mpr ⟨sub hz.1,hz.2⟩⟩

theorem orderedFree (p : Y X → F X)
    (mistakes : ∀ s, realS H s → (core p s).card ≤ r) :
    solves H r (r+1) fit := by
  apply (liftRepair 0 (core p) (play p) (replay p H) ?_).1
  intro s hs
  have sub : errorSet s (play p (core p s)) ⊆ core p s :=
    fun z hz => ((existsHistory p s).choose_spec z).mpr (mem_filter.mp hz)
  exact (uCard sub).trans (mistakes s hs)
end
end SCPI8G2

set_option maxHeartbeats 1800000 in
theorem Conjectures.SampleCompression.OrderedMistakeReplay : (by
  classical
  exact ∀ (X : Type) [Fintype X] [LinearOrder X] (H : Set (X → Bool)) (r : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let solves := fun L : Y → F → Prop => ∃ D : Y → F,
      (∀ t, realS t → t.card = r → L t (D t)) ∧
      ∀ s, realS s → r+1 ≤ s.card → ∃ t ⊆ s, t.card = r ∧ fit s (D t)
    let stable := fun c : Y → Y => ∀ s, realS s → c s ⊆ s ∧
      ∀ t, c s ⊆ t → t ⊆ s → c t = c s
    ∀ p : Y → F,
      let hist := fun s u : Y => ∀ z, z ∈ u ↔ z ∈ s ∧
        p (u.filter (fun y => y.1 < z.1)) z.1 ≠ z.2
      (∀ s, ∃! u, hist s u) ∧
      (∃ c : Y → Y, stable c ∧ ∀ s, hist s (c s)) ∧
      ((∀ s u, realS s → hist s u → u.card ≤ r) → solves fit)) := by
  classical
  intro X ix lo H r
  dsimp only
  intro p
  refine ⟨?_, ⟨SCPI8G2.core p,SCPI8G2.replay p H,fun s => (SCPI8G2.existsHistory p s).choose_spec⟩,?_⟩
  · intro s
    obtain ⟨u,hu⟩ := SCPI8G2.existsHistory p s
    exact ⟨u,hu,fun v hv => SCPI8G2.uniqueHistory (p:=p) (s:=s) hv hu⟩
  · intro lim
    exact SCPI8G2.orderedFree (H:=H) (r:=r) p
      (fun s hs => lim s _ hs (SCPI8G2.existsHistory p s).choose_spec)

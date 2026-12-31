import Mathlib

namespace SCPI8G4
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
end SCPI8G4
namespace SCPI8G4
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
end SCPI8G4
namespace SCPI8G4
open Finset
open scoped Classical
noncomputable section
inductive Probe (X : Type) where
  | leaf (g : F X)
  | ask (z : X × Bool) (yes no : Probe X)

variable {X : Type}

def walk : Probe X → Y X → Y X × F X
  | .leaf g, _ => (∅,g)
  | .ask z y n, s =>
    if z ∈ s then (insert z (walk y s).1,(walk y s).2) else walk n s

theorem paidSub (P : Probe X) (s : Y X) : (walk P s).1 ⊆ s := by
  induction P with
  | leaf => exact empty_subset _
  | ask z y n hy hn =>
    rw [walk]
    split
    next h => exact insert_subset_iff.mpr ⟨h,hy⟩
    next => exact hn

theorem samePath (P : Probe X) (s t : Y X)
    (inT : (walk P s).1 ⊆ t) (sub : t ⊆ s) : walk P t = walk P s := by
  induction P with
  | leaf => rfl
  | ask z y n hy hn =>
    rw [walk] at inT
    rw [walk,walk]
    by_cases h : z ∈ s
    · rw [ite_eq_left h] at inT
      obtain ⟨hz,inc⟩ := insert_subset_iff.mp inT
      rw [ite_eq_left h,ite_eq_left hz,hy inc]
    · have h' : z ∉ t := fun m => h (sub m)
      rw [ite_eq_right h] at inT
      rw [ite_eq_right h,ite_eq_right h',hn inT]

variable [Fintype X] {H : Set (F X)} {r : ℕ}

theorem adaptive (k : ℕ) (P : Probe X)
    (lim : ∀ s, realS H s → ((walk P s).1 ∪ errorSet s (walk P s).2).card ≤ r) :
    solves H r (r+1) fit ∧
    ((∀ t, realS H t → t.card = r → origin H k (walk P t).1 (walk P t).2) →
      solves H r (r+1) (legal H k)) := by
  let c (s : Y X) := (walk P s).1
  let b (v : Y X) := (walk P v).2
  have st : stable H c := by
    intro s _
    exact ⟨paidSub P s,fun t i j => congrArg Prod.fst (samePath P s t i j)⟩
  have eq (s : Y X) : b (c s) = (walk P s).2 :=
    congrArg Prod.snd (samePath P s _ (Subset.refl _) (paidSub P s))
  have bound (s : Y X) (hs : realS H s) :
      (c s ∪ errorSet s (b (c s))).card ≤ r := by rw [eq]; exact lim s hs
  obtain ⟨free,conditional⟩ := liftRepair k c b st bound
  refine ⟨free,fun hk => conditional ?_⟩
  intro t ht e
  rw [eq]
  exact hk t ht e

end
end SCPI8G4

set_option maxHeartbeats 1800000 in
theorem Conjectures.SampleCompression.AdaptiveProbeReplay : (by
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
    let err := fun (s : Y) (f : F) => s.filter fun z => f z.1 ≠ z.2
    let origin := fun (v : Y) (f : F) => ∃ U ⊆ v, U.card ≤ k ∧ live U f
    let tree := fun w : Y → Y × F =>
      ∀ A : (Y → Y × F) → Prop, (∀ g : F, A (fun _ => (∅,g))) →
        (∀ (z : X × Bool) (a b : Y → Y × F), A a → A b →
          A (fun s => if z ∈ s then (insert z (a s).1, (a s).2) else b s)) → A w
    ∀ w : Y → Y × F, tree w →
      (∀ s, (w s).1 ⊆ s ∧ ∀ t, (w s).1 ⊆ t → t ⊆ s → w t = w s) ∧
      ((∀ s, realS s → ((w s).1 ∪ err s (w s).2).card ≤ r) →
        solves fit ∧ ((∀ t, realS t → t.card = r → origin (w t).1 (w t).2) → solves legal))) := by
  classical
  intro X ix H k r
  dsimp only
  intro w hw
  have ex : ∃ p : SCPI8G4.Probe X, SCPI8G4.walk p = w := by
    apply hw (fun f => ∃ p : SCPI8G4.Probe X, SCPI8G4.walk p = f)
    · intro g
      exact ⟨.leaf g,funext fun s => by rw [SCPI8G4.walk]⟩
    · rintro z a b ⟨l,rfl⟩ ⟨n,rfl⟩
      exact ⟨.ask z l n,funext fun s => by rw [SCPI8G4.walk]⟩
  obtain ⟨p,rfl⟩ := ex
  exact ⟨fun s => ⟨SCPI8G4.paidSub p s,SCPI8G4.samePath p s⟩,SCPI8G4.adaptive (H:=H) (r:=r) k p⟩

import Mathlib

/- PI8f by evelynshiao, Goldbach-Proofs contributors, Apache-2.0.
   Local theorem copy, renamed. SHA256 c6d9c056f0288c2a97003bfb1f9b395bfe4510a440a477dedf21b36f8b661cf1. -/
theorem SCPI8H5.originalReplacement : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ k),
        ∑ h, if fit s h then w V h else 0
    let W := fun w : Y → F → ℝ =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ score w s
    let tight := fun s => real s ∧ ∀ w, W w → score w s = 1
    ∀ (U : Y), U.card ≤ k → ∀ h g : F,
      (∃ w, W w ∧ 0 < w U h) →
      (∀ s, tight s → U ⊆ s → fit s h → fit s g) →
      ∃ v, W v ∧ 0 < v U g) := by
  classical
  intro X inst H k Y F fit real score W tight U _ h g hex keep
  obtain ⟨a, ha, pa⟩ := hex
  by_cases eq : g = h
  · exact ⟨a, ha, eq.symm ▸ pa⟩
  let bad := fun s : Y => real s ∧ U ⊆ s ∧ fit s h ∧ ¬ fit s g
  have build (S : Finset Y) : ∃ w, W w ∧ ∃ d : ℝ, 0 < d ∧ d ≤ w U h ∧
      ∀ s ∈ S, bad s → 1 + d ≤ score w s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨a, ha, a U h, pa, le_rfl, by simp⟩
    | @insert t S _ ih =>
      obtain ⟨w, hw, d, pd, hd, hs⟩ := ih
      by_cases bt : bad t
      · have ex : ∃ z, W z ∧ score z t ≠ 1 := by
          by_contra! no
          exact bt.2.2.2 (keep t ⟨bt.1, no⟩ bt.2.1 bt.2.2.1)
        obtain ⟨z, hz, ne⟩ := ex
        have gt := lt_of_le_of_ne (hz.2.2 t bt.1) (Ne.symm ne)
        let m := fun V f => (w V f + z V f) / 2
        have avg (s : Y) : score m s = (score w s + score z s) / 2 := by
          simp only [score, Finset.sum_div, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro V _
          apply Finset.sum_congr rfl
          intro f _
          by_cases hf : fit s f <;> simp [hf, m]
        have hm : W m := by
          refine ⟨fun V f => div_nonneg (add_nonneg (hw.1 V f) (hz.1 V f)) (by norm_num), ?_, ?_⟩
          · intro V
            simp only [m, ← Finset.sum_div, Finset.sum_add_distrib, hw.2.1, hz.2.1]
            norm_num
          · intro s r
            rw [avg]
            linarith [hw.2.2 s r, hz.2.2 s r]
        let e := min d (score z t - 1)
        have ed : e ≤ d := min_le_left _ _
        have et : e ≤ score z t - 1 := min_le_right _ _
        refine ⟨m, hm, e / 2, div_pos (lt_min pd (sub_pos.mpr gt)) (by norm_num), ?_, ?_⟩
        · change e / 2 ≤ (w U h + z U h) / 2
          linarith [hz.1 U h]
        · intro s mem b
          rw [avg]
          rcases Finset.mem_insert.mp mem with rfl | mem
          · linarith [hw.2.2 s b.1]
          · linarith [hs s mem b, hz.2.2 s b.1]
      · refine ⟨w, hw, d, pd, hd, ?_⟩
        intro s mem b
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact (bt b).elim
        · exact hs s mem b
  obtain ⟨w, hw, d, pd, hd, hs⟩ := build Finset.univ
  let delta := fun (f : F) (V : Y) (j : F) => if V = U then (if j = f then d else 0) else 0
  let v := fun V j => w V j - delta h V j + delta g V j
  have mass (V : Y) (B : Finset F) :
      ∑ j ∈ B, v V j = (∑ j ∈ B, w V j) - (if V = U then (if h ∈ B then d else 0) else 0) +
        (if V = U then (if g ∈ B then d else 0) else 0) := by
    by_cases e : V = U <;> simp [v, delta, e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro V j
    refine add_nonneg (sub_nonneg.mpr ?_) ?_
    · by_cases e : V = U
      · subst V
        by_cases q : j = h
        · subst j
          simpa [delta] using hd
        · simpa [delta, q] using hw.1 U j
      · simpa [delta, e] using hw.1 V j
    · unfold delta
      split_ifs <;> first | exact pd.le | exact le_rfl
  · intro V
    rw [mass, hw.2.1]
    simp
  · intro s r
    let A := s.powerset.filter (fun V => V.card ≤ k)
    let B := Finset.univ.filter (fun j : F => fit s j)
    have form (u : Y → F → ℝ) : score u s = ∑ V ∈ A, ∑ j ∈ B, u V j := by
      simp only [score, A, B, Finset.sum_filter]
    have diff : score v s = score w s - (if U ∈ A then (if h ∈ B then d else 0) else 0) +
        (if U ∈ A then (if g ∈ B then d else 0) else 0) := by
      rw [form, form]
      simp only [mass, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [diff]
    have base := hw.2.2 s r
    by_cases u : U ∈ A
    · by_cases p : h ∈ B
      · by_cases q : g ∈ B
        · simpa [u, p, q] using base
        · have b : bad s := ⟨r, Finset.mem_powerset.mp (Finset.mem_filter.mp u).1,
            (Finset.mem_filter.mp p).2, fun x => q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x⟩)⟩
          simp only [u, p, q, ↓reduceIte]
          linarith [hs s (Finset.mem_univ _) b]
      · by_cases q : g ∈ B <;> simp [u, p, q] <;> linarith
    · simpa [u] using base
  · simp [v, delta, eq]
    exact add_pos_of_nonneg_of_pos (hw.1 U g) pd
namespace SCPI8H5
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
theorem replaceCandidate (uk : U.card ≤ k) (src : live H k U h)
    (keep : ∀ a, tight H k a → U ⊆ a → fit a h → fit a g) : live H k U g :=
  SCPI8H5.originalReplacement X H k U uk h g src keep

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
end SCPI8H5
namespace SCPI8H5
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
end SCPI8H5
namespace SCPI8H5
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (F X)} {k : ℕ}
variable {U p : Y X} {h g : F X}

def traceHit (H : Set (F X)) (k : ℕ) (U : Y X) (h : F X) (s : Y X) :=
  tight H k s ∧ U ⊆ s ∧ fit s h

def forced (H : Set (F X)) (k : ℕ) (U : Y X) (h : F X) : Y X :=
  univ.filter fun z => ∃ s, traceHit H k U h s ∧ z ∈ s

theorem agreeForced :
    fit (forced H k U h) g ↔ ∀ s, traceHit H k U h s → fit s g := by
  constructor
  · intro ok s hs z hz
    exact ok z (mem_filter.mpr ⟨mem_univ _,s,hs,hz⟩)
  · intro ok z hz
    obtain ⟨s,hs,hz'⟩ := (mem_filter.mp hz).2
    exact ok s hs z hz'

theorem liveOnForced (uk : U.card ≤ k) (src : live H k U h)
    (ok : fit (forced H k U h) g) : live H k U g :=
  replaceCandidate uk src (fun s ht hu hh => agreeForced.mp ok s ⟨ht,hu,hh⟩)

def plusCost (H : Set (F X)) (k : ℕ) (U : Y X) (h : F X) (p : Y X) :=
  univ.filter fun x => (x,true) ∈ p ∨ (x,true) ∈ forced H k U h

theorem trim (uk : U.card ≤ k) (src : live H k U h) (hp : fit p h) :
    ∃ g, live H k U g ∧ fit p g ∧ pos g = plusCost H k U h p := by
  let R := plusCost H k U h p
  let g : F X := fun x => decide (x ∈ R)
  have fh : fit (forced H k U h) h := agreeForced.mpr (fun _ hs => hs.2.2)
  have hit (z : X × Bool) (hz : z ∈ p ∨ z ∈ forced H k U h) : g z.1 = z.2 := by
    have e : h z.1 = z.2 := hz.elim (hp z) (fh z)
    rcases z with ⟨x,_|_⟩
    · have hn : x ∉ R := by
        intro hx
        have et : h x = true := ((mem_filter.mp hx).2).elim (hp (x,true)) (fh (x,true))
        exact Bool.false_ne_true (e.symm.trans et)
      exact decide_eq_false hn
    · exact decide_eq_true (mem_filter.mpr ⟨mem_univ _,hz⟩)
  refine ⟨g, liveOnForced uk src (fun z hz => hit z (.inr hz)),fun z hz => hit z (.inl hz),?_⟩
  ext x
  simp [pos,g,R]

end
end SCPI8H5
namespace SCPI8H5
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (F X)} {k r : ℕ}

/-- Use h on the tight coordinates and b elsewhere. -/
def glue (K : Y X) (h b : F X) : F X :=
  fun x => if ∃ y, (x,y) ∈ K then h x else b x

theorem glueLive {U : Y X} {h : F X} (uk : U.card ≤ k) (src : live H k U h) (b : F X) :
    live H k U (glue (forced H k U h) h b) := by
  have hf : fit (forced H k U h) h := agreeForced.mpr (fun _ e => e.2.2)
  apply liveOnForced uk src
  rintro ⟨x,y⟩ hx
  have he : ∃ z, (x,z) ∈ forced H k U h := ⟨y,hx⟩
  simpa only [glue,ite_eq_left he] using hf (x,y) hx

/-- Exact test, including the fact that the message itself may be overwritten. -/
theorem projected {t : Y X} {g : F X} :
    legal H k t g ↔ fit t g ∧ ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, live H k U h ∧
      ∀ x, (∀ y : Bool, (x,y) ∉ t) → ∀ y, (x,y) ∈ forced H k U h → g x = y := by
  constructor
  · rintro ⟨hg,U,hu,uk,h,src,e⟩
    refine ⟨hg,U,hu,uk,h,src,?_⟩
    have hf : fit (forced H k U h) h := agreeForced.mpr (fun _ hs => hs.2.2)
    intro x out y hy
    exact (e x out).trans (hf (x,y) hy)
  · rintro ⟨hg,U,hu,uk,h,src,e⟩
    refine ⟨hg,U,hu,uk,_,glueLive uk src g,?_⟩
    intro x out
    unfold glue
    split
    next hx =>
      obtain ⟨y,hy⟩ := hx
      have hf : fit (forced H k U h) h := agreeForced.mpr (fun _ hs => hs.2.2)
      exact (e x out y hy).trans (hf (x,y) hy).symm
    next => rfl

def conflicts (s K : Y X) := s.filter fun z => (z.1,!z.2) ∈ K

/-- A free stable core can pay for forced off-core disagreements by
    adding them to the transmitted set. The source depends only on the core. -/
theorem transfer (c : Y X → Y X) (b : Y X → F X)
    (U : Y X → Y X) (h : Y X → F X)
    (st : stable H c)
    (src : ∀ s, realS H s → U (c s) ⊆ c s ∧
      (U (c s)).card ≤ k ∧ live H k (U (c s)) (h (c s)))
    (bound : ∀ s, realS H s → (c s ∪ errorSet s (b (c s)) ∪
      conflicts s (forced H k (U (c s)) (h (c s)))).card ≤ r) :
    solves H r (r+1) (legal H k) := by
  let K (v : Y X) := forced H k (U v) (h v)
  let a (v : Y X) := glue (K v) (h v) (b v)
  have lim (s : Y X) (hs : realS H s) :
      (c s ∪ errorSet s (a (c s))).card ≤ r := by
    refine le_trans (card_le_card ?_) (bound s hs)
    intro z hz
    rcases mem_union.mp hz with hc|he
    · exact mem_union_left _ (mem_union_left _ hc)
    obtain ⟨inc,wrong⟩ := mem_filter.mp he
    by_cases hit : ∃ y, (z.1,y) ∈ K (c s)
    · obtain ⟨y,hy⟩ := hit
      have hf : fit (K (c s)) (h (c s)) :=
        agreeForced.mpr (fun _ h' => h'.2.2)
      have eq : y = !z.2 := by
        have n : y ≠ z.2 := by
          intro e
          exact wrong ((ite_eq_left (show ∃ b, (z.1,b) ∈ K (c s) from ⟨y,hy⟩)).trans
            ((hf (z.1,y) hy).trans e))
        revert n
        cases z.2 <;> cases y <;> decide
      apply mem_union_right
      exact mem_filter.mpr ⟨inc,eq ▸ hy⟩
    · apply mem_union_left
      apply mem_union_right
      exact mem_filter.mpr ⟨inc,by simpa only [a,glue,ite_eq_right hit] using wrong⟩
  apply (liftRepair k c a st lim).2
  intro t ht _
  obtain ⟨sub,ku,live'⟩ := src t ht
  exact ⟨_,sub,ku,glueLive ku live' _⟩
end
end SCPI8H5

set_option maxHeartbeats 1800000 in
theorem Conjectures.SampleCompression.ForcedDisagreementRepair : (by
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
    let tight := fun s : Y => realS s ∧ ∀ w, W k w → score k w s = 1
    let K := fun (U : Y) (h : F) => Finset.univ.filter fun z : X × Bool =>
      ∃ s, (tight s ∧ U ⊆ s ∧ fit s h) ∧ z ∈ s
    let err := fun (s : Y) (f : F) => s.filter fun z => f z.1 ≠ z.2
    let stable := fun c : Y → Y => ∀ s, realS s → c s ⊆ s ∧
      ∀ t, c s ⊆ t → t ⊆ s → c t = c s
    let J := fun s L : Y => s.filter fun z => (z.1,!z.2) ∈ L
    ∀ (c : Y → Y) (v : Y → F) (U : Y → Y) (h : Y → F), stable c →
      (∀ s, realS s → U (c s) ⊆ c s ∧ (U (c s)).card ≤ k ∧ live (U (c s)) (h (c s))) →
      (∀ s, realS s → (c s ∪ err s (v (c s)) ∪ J s (K (U (c s)) (h (c s)))).card ≤ r) →
      solves legal) := by
  classical
  intro X ix H k r Y F fit realS score W live legal solves tight K
  have keq : K = SCPI8H5.forced H k := by
    funext U h
    ext z
    simp only [K,SCPI8H5.forced,Finset.mem_filter]
    rfl
  rw [keq]
  exact SCPI8H5.transfer (H:=H) (k:=k) (r:=r)

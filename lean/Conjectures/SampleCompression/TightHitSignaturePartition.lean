import Mathlib

/- PI8f by evelynshiao, Goldbach-Proofs contributors, Apache-2.0.
   Local theorem copy, renamed. SHA256 c6d9c056f0288c2a97003bfb1f9b395bfe4510a440a477dedf21b36f8b661cf1. -/
theorem SCPI8H1.originalReplacement : (by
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
namespace SCPI8H1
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
  SCPI8H1.originalReplacement X H k U uk h g src keep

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
end SCPI8H1
namespace SCPI8H1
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

/- Adaptation of evelynshiao's TightRowReplacement proof, Goldbach-Proofs
   contributors (Apache-2.0). Source SHA256 c6d9c056f0288c2a97003bfb1f9b395bfe4510a440a477dedf21b36f8b661cf1.
   We retain the exact transfer identity to forbid a strict gain on a tight row. -/

theorem noGain : (by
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
      ∀ t, tight t → U ⊆ t → fit t g → fit t h) := by
  classical
  intro X inst H k Y F fit real score W tight U ku h g hex keep t₀ ht₀ sub₀ fg₀
  obtain ⟨a, ha, pa⟩ := hex
  by_contra miss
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
  suffices ok : W v by
    let s := t₀
    let A := s.powerset.filter (fun V => V.card ≤ k)
    let B := Finset.univ.filter (fun j : F => fit s j)
    have form (u : Y → F → ℝ) : score u s = ∑ V ∈ A, ∑ j ∈ B, u V j := by
      simp only [score, A, B, Finset.sum_filter]
    have diff : score v s = score w s - (if U ∈ A then (if h ∈ B then d else 0) else 0) +
        (if U ∈ A then (if g ∈ B then d else 0) else 0) := by
      rw [form, form]
      simp only [mass, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have u : U ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub₀,ku⟩
    have hg : g ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fg₀⟩
    have nh : h ∉ B := fun hh => miss (Finset.mem_filter.mp hh).2
    simp only [u, nh, hg, ↓reduceIte] at diff
    have ew : score w s = 1 := ht₀.2 w hw
    have ev : score v s = 1 := ht₀.2 v ok
    linarith only [ew, ev, diff, pd]
  refine ⟨?_, ?_, ?_⟩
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

/-- Each nonempty intersection of two allowed cylinders forces the
    *same* signature. The two sources must refer to the same message. -/
theorem signature (uk : U.card ≤ k) (src : live H k U h)
    (ok : fit (forced H k U h) g) :
    forced H k U h = forced H k U g := by
  have keep (s : Y X) (ht : tight H k s) (hu : U ⊆ s) (fh : fit s h) : fit s g :=
    agreeForced.mp ok s ⟨ht,hu,fh⟩
  have rev := noGain X H k U uk h g src keep
  ext z
  simp only [forced,mem_filter]
  constructor
  · rintro ⟨hz,s,⟨ht,hu,hh⟩,hs⟩
    exact ⟨hz,s,⟨ht,hu,keep s ht hu hh⟩,hs⟩
  · rintro ⟨hz,s,⟨ht,hu,hg⟩,hs⟩
    exact ⟨hz,s,⟨ht,hu,rev s ht hu hg⟩,hs⟩

theorem partition (uk : U.card ≤ k) (ah : live H k U h) (ag : live H k U g)
    (w : F X) (h1 : fit (forced H k U h) w) (h2 : fit (forced H k U g) w) :
    forced H k U h = forced H k U g :=
  (signature uk ah h1).trans (signature uk ag h2).symm

end
end SCPI8H1

set_option maxHeartbeats 1800000 in
theorem Conjectures.SampleCompression.TightHitSignaturePartition : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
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
    let tight := fun s : Y => realS s ∧ ∀ w, W k w → score k w s = 1
    let K := fun (U : Y) (h : F) => Finset.univ.filter fun z : X × Bool =>
      ∃ s, (tight s ∧ U ⊆ s ∧ fit s h) ∧ z ∈ s
    ∀ U : Y, U.card ≤ k →
      (∀ h g, live U h → fit (K U h) g → live U g ∧ K U h = K U g) ∧
      (∀ h g v, live U h → live U g → fit (K U h) v → fit (K U g) v → K U h = K U g)) := by
  classical
  intro X ix H k Y F fit realS score W live tight K
  have keq : K = SCPI8H1.forced H k := by
    funext U h
    ext z
    simp only [K,SCPI8H1.forced,Finset.mem_filter]
    rfl
  rw [keq]
  intro U uk
  exact ⟨fun h g src hg =>
    ⟨SCPI8H1.liveOnForced (H:=H) (k:=k) (h:=h) (g:=g) uk src hg,
     SCPI8H1.signature (H:=H) (k:=k) (h:=h) (g:=g) uk src hg⟩,
    fun h g v ah ag => SCPI8H1.partition (H:=H) (k:=k) (h:=h) (g:=g) uk ah ag v⟩

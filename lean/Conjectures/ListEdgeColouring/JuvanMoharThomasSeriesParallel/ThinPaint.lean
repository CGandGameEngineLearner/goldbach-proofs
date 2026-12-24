import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinBoard
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinPalette

/-!
Patching a coloring of a subset. Local choices are witnessed by a list of
edge-color pairs so that we can check all constraints before extracting a
single total function. Entries on disjoint edges may repeat a color.
-/

open Finset
namespace ThinGraph

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}

def Meet (D : E → Sym2 V) (e f : E) := ∃ x, x ∈ D e ∧ x ∈ D f

theorem Meet.rev (h : Meet D e f) : Meet D f e := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨x,b,a⟩

def Compat (D : E → Sym2 V) (a b : E × ℕ) :=
  a.2 ≠ b.2 ∨ ¬ Meet D a.1 b.1

theorem Compat.rev {a b : E × ℕ} (h : Compat D a b) : Compat D b a :=
  h.imp Ne.symm fun g h => g h.rev

theorem Edge.apart (he : Edge D S x y e) (hf : Edge D S u v f)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) : ¬ Meet D e f := by
  rintro ⟨z,ze,zf⟩
  rw [he.eq,Sym2.mem_iff] at ze
  rw [hf.eq,Sym2.mem_iff] at zf
  rcases ze with rfl | rfl
  · exact zf.elim xu xv
  exact zf.elim yu yv

theorem good_pair {l : List (E × ℕ)} (p : l.Pairwise (Compat D))
    {a b : E × ℕ} (ha : a ∈ l) (hb : b ∈ l) (ne : a.1 ≠ b.1) : Compat D a b := by
  induction l with
  | nil => simp at ha
  | cons m l ih =>
    obtain ⟨pm,pl⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp ha with rfl | h <;> rcases List.mem_cons.mp hb with eq | h'
    · exact (ne (congrArg Prod.fst eq.symm)).elim
    · exact pm b h'
    · subst b
      exact (pm a h).rev
    exact ih pl h h'

noncomputable def pool (D : E → Sym2 V) (T : Finset E) (L : E → Finset ℕ)
    (c : E → ℕ) (e : E) : Finset ℕ := by
  classical
  exact (L e).filter fun a => ∀ f ∈ T, Meet D e f → a ≠ c f

theorem in_pool {a : ℕ} : a ∈ pool D T L c e ↔
    a ∈ L e ∧ ∀ f ∈ T, Meet D e f → a ≠ c f := by
  classical
  exact mem_filter

theorem Paint.add (p : Paint D T L c) (l : List (E × ℕ))
    (all : ∀ e ∈ S, e ∈ T ∨ ∃ a, (e,a) ∈ l)
    (good : ∀ z ∈ l, z.2 ∈ pool D T L c z.1)
    (pw : l.Pairwise (Compat D)) :
    ∃ d, Paint D S L d ∧ ∀ e ∈ T, d e = c e := by
  classical
  let d : E → ℕ := fun e =>
    if h : e ∈ T then c e else if a : ∃ x, (e,x) ∈ l then a.choose else 0
  have same (e) (me : e ∈ T) : d e = c e := by simp [d,me]
  have alt (e) (me : e ∈ S) : (e ∈ T ∧ d e = c e) ∨ (e,d e) ∈ l := by
    by_cases m : e ∈ T
    · exact .inl ⟨m,same e m⟩
    have a := (all e me).resolve_left m
    right
    simp only [d,dite_eq_right m,dite_eq_left a]
    exact a.choose_spec
  refine ⟨d,⟨?_,?_⟩,same⟩
  · rintro e me f mf ⟨ne,h⟩
    change Meet D e f at h
    rcases alt e me with ⟨ae,eq⟩ | pe <;> rcases alt f mf with ⟨af,fq⟩ | pf
    · rw [eq,fq]
      exact p.proper _ ae _ af ⟨ne,h⟩
    · rw [eq]
      exact ((in_pool.mp (good _ pf)).2 e ae h.rev).symm
    · rw [fq]
      exact (in_pool.mp (good _ pe)).2 f af h
    exact (good_pair pw pe pf ne).resolve_right (fun no => no h)
  intro e me
  rcases alt e me with ⟨ae,eq⟩ | pe
  · rw [eq]
    exact p.fits _ ae
  exact (in_pool.mp (good _ pe)).1

variable [DecidableEq V] [DecidableEq E]

def Smaller (V : Type) [DecidableEq V] (S : Finset E) (k : ℕ) :=
  ∀ ⦃T : Finset E⦄, T ⊂ S → ∀ {D : E → Sym2 V} {L : E → Finset ℕ},
    Board D T k → Supply T L k → Sol D T L

omit [DecidableEq V] in
theorem remove_strict (me : e ∈ S) (fe : e ∈ F) : S \ F ⊂ S :=
  (ssubset_iff_of_subset sdiff_subset).mpr ⟨e,me,fun he => (mem_sdiff.mp he).2 fe⟩

theorem Board.trim (h : Board D S k) (ih : Smaller V S k) (hl : Supply S L k)
    (me : e ∈ S) (fe : e ∈ F) : Sol D (S \ F) L :=
  ih (remove_strict me fe) (h.sub sdiff_subset) (hl.sub sdiff_subset)

omit [DecidableEq V] in
theorem Paint.finish (p : Paint D (S \ F) L c) (l : List (E × ℕ))
    (all : ∀ e ∈ F, ∃ a, (e,a) ∈ l)
    (good : ∀ z ∈ l, z.2 ∈ pool D (S \ F) L c z.1)
    (pw : l.Pairwise (Compat D)) : Sol D S L := by
  have cover (e) (me : e ∈ S) : e ∈ S \ F ∨ ∃ a, (e,a) ∈ l := by
    by_cases mf : e ∈ F
    · exact .inr (all e mf)
    exact .inl (mem_sdiff.mpr ⟨me,mf⟩)
  obtain ⟨d,q,_⟩ := p.add l cover good pw
  exact ⟨d,q⟩

theorem star_trim (D : E → Sym2 V) (S F : Finset E) (x : V) :
    star D (S \ F) x = star D S x \ F := by
  ext e
  simp only [in_star,mem_sdiff]
  tauto

theorem star_clear (h : star D S x ⊆ F) : star D (S \ F) x = ∅ := by
  rw [star_trim,sdiff_eq_empty_iff_subset.mpr h]

theorem star_save (h : Board D S k) (he : e ∈ star D S x)
    (hf : f ∈ star D S x) (ne : e ≠ f) (fe : e ∈ F) (ff : f ∈ F) :
    Finset.card (star D (S \ F) x) + 2 ≤ k := by
  rw [star_trim]
  have le : 2 ≤ #(star D S x ∩ F) :=
    one_lt_card.mpr ⟨e,mem_inter.mpr ⟨he,fe⟩,f,mem_inter.mpr ⟨hf,ff⟩,ne⟩
  exact (Nat.add_le_add_left le _).trans
    ((card_sdiff_add_card_inter _ _).le.trans (h.bound x))

theorem Edge.spare (he : Edge D S x y e) (c : E → ℕ) (hl : Supply S L k)
    {n : ℕ} (le : #(star D T x) + #(star D T y) + n ≤ k) :
    n ≤ #(pool D T L c e) := by
  let forbidden := (star D T x ∪ star D T y).image c
  have low : L e \ forbidden ⊆ pool D T L c e := by
    intro a ma
    obtain ⟨ml,nm⟩ := mem_sdiff.mp ma
    refine in_pool.mpr ⟨ml,?_⟩
    rintro f mf ⟨w,we,wf⟩ rfl
    apply nm
    apply mem_image_of_mem
    rw [he.eq,Sym2.mem_iff] at we
    rcases we with rfl | rfl
    · exact mem_union_left _ (in_star.mpr ⟨mf,wf⟩)
    exact mem_union_right _ (in_star.mpr ⟨mf,wf⟩)
  have size : #(forbidden) ≤ #(star D T x) + #(star D T y) :=
    card_image_le.trans (card_union_le _ _)
  have room := (hl _ he.mem).trans (card_le_card_sdiff_add_card (s := L e) (t := forbidden))
  exact le_trans (by omega) (card_le_card low)

theorem Edge.spare_two (he : Edge D S x y e) (c : E → ℕ) (hl : Supply S L k)
    (empty : star D (S \ F) x = ∅) (low : #(star D (S \ F) y) + 2 ≤ k) :
    2 ≤ #(pool D (S \ F) L c e) :=
  he.spare c hl (by simpa [empty] using low)

theorem Edge.spare_all (he : Edge D S x y e) (c : E → ℕ) (hl : Supply S L k)
    (a : star D (S \ F) x = ∅) (b : star D (S \ F) y = ∅) :
    k ≤ #(pool D (S \ F) L c e) :=
  he.spare c hl (by simp [a,b])

theorem Edge.repair (he : Edge D S x y e) (hl : Supply S L k)
    (p : Paint D (S.erase e) L c) (small : #(star D S x) + #(star D S y) ≤ k + 1) :
    ∃ d, Paint D S L d ∧ ∀ f ∈ S.erase e, d f = c f := by
  have pos (u) (hu : e ∈ star D S u) : #(star D (S.erase e) u) + 1 = #(star D S u) := by
    rw [← sdiff_singleton_eq_erase,star_trim,sdiff_singleton_eq_erase]
    exact card_erase_add_one hu
  have hx := pos _ he.here
  have hy := pos _ he.flip.here
  obtain ⟨a,ma⟩ := card_pos.mp (he.spare (T := S.erase e) (n := 1) c hl (by omega))
  refine p.add [(e,a)] ?_ ?_ (by simp)
  · intro f mf
    by_cases eq : f = e
    · subst f
      exact .inr ⟨a,by simp⟩
    exact .inl (mem_erase.mpr ⟨eq,mf⟩)
  simpa using ma

theorem Board.greedy (h : Board D S k) (ih : Smaller V S k) (hl : Supply S L k)
    (ex : Link D S x y) (small : #(star D S x) + #(star D S y) ≤ k + 1) :
    Sol D S L := by
  obtain ⟨e,he⟩ := ex
  obtain ⟨c,p⟩ := ih (erase_ssubset he.mem) (h.sub (erase_subset _ _)) (hl.sub (erase_subset _ _))
  obtain ⟨d,q,_⟩ := he.repair hl p small
  exact ⟨d,q⟩

end ThinGraph

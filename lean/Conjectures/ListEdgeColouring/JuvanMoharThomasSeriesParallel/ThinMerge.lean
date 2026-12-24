import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinPaint
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinMinor

/-!
Contracting the base of a triangle after its three edges are removed.
Only two stubs remain at its ends. Identifying those ends enforces distinct
boundary colors. If the stubs already meet we can omit the contraction.
-/

open Finset
namespace ThinGraph

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}
variable [DecidableEq V] {r : V}

omit [DecidableEq V] in
theorem pair_ends (t : Sym2 V) : ∃ x y, t = s(x,y) :=
  Sym2.inductionOn t fun x y => ⟨x,y,rfl⟩

def foldAt (D : E → Sym2 V) (w u : V) (g : E) := (D g).map (squash w u)

theorem fold_edge (he : Edge D T x y e) (w u : V) :
    Edge (foldAt D w u) T (squash w u x) (squash w u y) e :=
  ⟨he.mem,by rw [foldAt,he.eq]; rfl⟩

theorem Paint.unfold (p : Paint (foldAt D w u) T L c) : Paint D T L c := by
  refine ⟨?_,p.fits⟩
  rintro e me f mf ⟨ne,x,hx,hf⟩
  obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨z,fq⟩ := Sym2.mem_iff_exists.mp hf
  exact p.proper _ me _ mf ⟨ne,_,(fold_edge (Edge.mk me eq) w u).left,
    (fold_edge (Edge.mk mf fq) w u).left⟩

theorem Board.fold_safe (h : Board D S k) (su : T ⊆ S) (wu : Link D S w u) :
    Safe (Link (foldAt D w u) T) := by
  apply h.safe.squeeze wu
  rintro x y ⟨g,hg⟩
  obtain ⟨a,b,eq⟩ := pair_ends (D g)
  have r : Edge D T a b g := ⟨hg.mem,eq⟩
  rcases Sym2.eq_iff.mp ((fold_edge r w u).eq.symm.trans hg.eq) with d | d
  · exact ⟨a,b,r.link.up su,d⟩
  exact ⟨b,a,r.flip.link.up su,d.2,d.1⟩

structure Stubs (D : E → Sym2 V) (T : Finset E) (w u z r : V) (e f : E) : Prop where
  left : Edge D T w z e
  right : Edge D T u r f
  singleL : star D T w ⊆ {e}
  singleR : star D T u ⊆ {f}
  wr : w ≠ r
  uz : u ≠ z
  wu : w ≠ u

theorem Stubs.ne (p : Stubs D T w u z r e f) : e ≠ f := by
  rintro rfl
  have v := p.right.left
  rw [p.left.eq,Sym2.mem_iff] at v
  exact v.elim p.wu.symm p.uz

theorem Stubs.stay (p : Stubs D T w u z r e f) (mg : g ∈ T) (ne : g ≠ f) :
    foldAt D w u g = D g := by
  have no : u ∉ D g := fun a =>
    ne (mem_singleton.mp (p.singleR (in_star.mpr ⟨mg,a⟩)))
  obtain ⟨x,y,eq⟩ := pair_ends (D g)
  rw [eq,Sym2.mem_iff] at no
  have ux : x ≠ u := fun ex => no (.inl ex.symm)
  have uy : y ≠ u := fun ey => no (.inr ey.symm)
  rw [foldAt,eq]
  change s(squash w u x,squash w u y) = _
  rw [squash,ite_eq_right ux,squash,ite_eq_right uy]

theorem Stubs.move (p : Stubs D T w u z r e f) (h : Board D T k) :
    Edge (foldAt D w u) T w r f := by
  have ru := (h.graph.ne p.right.link).symm
  simpa [squash,ru] using fold_edge p.right w u

theorem Stubs.unique (p : Stubs D T w u z r e f) (h : Board D T k)
    (zr : z ≠ r) (mg : g ∈ T) (eq : foldAt D w u g = foldAt D w u f) : g = f := by
  by_contra ne
  have eg : Edge D T w r g :=
    ⟨mg,(p.stay mg ne).symm.trans (eq.trans (p.move h).eq)⟩
  have ge := mem_singleton.mp (p.singleL eg.here)
  exact p.left.diff eg zr ge.symm

theorem Stubs.fold (p : Stubs D T w u z r e f) (h : Board D S k)
    (su : T ⊆ S) (wu : Link D S w u) (zr : z ≠ r) (hk : 2 ≤ k) :
    Board (foldAt D w u) T k := by
  classical
  have ht := h.sub su
  have move := p.move ht
  refine ⟨?_,?_,h.fold_safe su wu,?_⟩
  · intro g mg
    by_cases gf : g = f
    · rw [gf,move.eq,Sym2.mk_isDiag_iff]
      exact p.wr
    rw [p.stay mg gf]
    exact ht.loop _ mg
  · intro g mg i mi eq
    by_cases gf : g = f
    · subst g
      exact (p.unique ht zr mi eq.symm).symm
    by_cases fi : i = f
    · subst i
      exact p.unique ht zr mg eq
    rw [p.stay mg gf,p.stay mi fi] at eq
    exact ht.inj mg mi eq
  intro x
  by_cases xw : x = w
  · subst x
    have sub : star (foldAt D w u) T w ⊆ {e,f} := by
      intro g mg
      obtain ⟨gt,gw⟩ := in_star.mp mg
      by_cases gf : g = f
      · simp [gf]
      rw [p.stay gt gf] at gw
      exact mem_insert.mpr (.inl (mem_singleton.mp (p.singleL (in_star.mpr ⟨gt,gw⟩))))
    exact (card_le_card sub).trans (card_le_two.trans hk)
  have sub : star (foldAt D w u) T x ⊆ star D T x := by
    intro g mg
    obtain ⟨gt,gx⟩ := in_star.mp mg
    refine in_star.mpr ⟨gt,?_⟩
    by_cases gf : g = f
    · subst g
      rw [move.eq,Sym2.mem_iff] at gx
      rw [gx.resolve_left xw]
      exact p.right.right
    rwa [p.stay gt gf] at gx
  exact (card_le_card sub).trans (ht.bound _)

theorem Stubs.distinct (p : Stubs D T w u z r e f) (h : Board D S k)
    (ih : Smaller V S k) (su : T ⊂ S) (wu : Link D S w u) (hk : 2 ≤ k)
    (hl : Supply T L k) : ∃ c, Paint D T L c ∧ c e ≠ c f := by
  by_cases zr : z = r
  · subst r
    obtain ⟨c,pc⟩ := ih su (h.sub su.1) hl
    exact ⟨c,pc,pc.proper _ p.left.mem _ p.right.mem ⟨p.ne,z,p.left.right,p.right.right⟩⟩
  obtain ⟨c,pc⟩ := ih su (p.fold h su.1 wu zr hk) hl
  have stay : w ∈ foldAt D w u e := by rw [p.stay p.left.mem p.ne]; exact p.left.left
  exact ⟨c,pc.unfold,pc.proper _ p.left.mem _ p.right.mem
    ⟨p.ne,w,stay,(p.move (h.sub su.1)).left⟩⟩

omit [DecidableEq V] in
theorem mark_size {A : Finset ℕ} {m : ℕ} (free : m ∉ A) (a : ℕ) :
    Finset.card A ≤ #(insert m (A.erase a)) := by
  rw [card_insert_of_notMem (fun h => free (mem_of_mem_erase h))]
  by_cases ha : a ∈ A
  · rw [card_erase_add_one ha]
  rw [erase_eq_of_notMem ha]
  omega

variable [DecidableEq E]

/-- Local transfer for any two individually repairable edges. A solver
forcing different colors for arbitrary lists of the prescribed size also
lets us exclude any single ordered pair of colors. -/
theorem avoid_pair (he : Edge D T w z e) (hf : Edge D T u r f)
    (ne : e ≠ f) (hl : Supply T L k)
    (costL : #(star D T w) + #(star D T z) ≤ k + 1)
    (costR : #(star D T u) + #(star D T r) ≤ k + 1)
    (different : ∀ J, Supply T J k → ∃ c, Paint D T J c ∧ c e ≠ c f)
    (a b : ℕ) : ∃ c, Paint D T L c ∧ (c e ≠ a ∨ c f ≠ b) := by
  obtain ⟨m,fresh⟩ := exists_notMem (L e ∪ L f)
  have le : m ∉ L e := fun h => fresh (mem_union_left _ h)
  have lf : m ∉ L f := fun h => fresh (mem_union_right _ h)
  let J := fun g => if g = e then insert m ((L e).erase a)
    else if g = f then insert m ((L f).erase b) else L g
  have supply : Supply T J k := by
    intro g mg
    by_cases ge : g = e
    · simpa [J,ge] using (hl _ he.mem).trans (mark_size le a)
    by_cases gf : g = f
    · simpa [J,gf,ne.symm] using (hl _ hf.mem).trans (mark_size lf b)
    simpa [J,ge,gf] using hl g mg
  obtain ⟨c,p,distinct⟩ := different J supply
  have pe : c e = m ∨ c e ≠ a ∧ c e ∈ L e := by
    simpa [J] using p.fits e he.mem
  have pf : c f = m ∨ c f ≠ b ∧ c f ∈ L f := by
    simpa [J,ne.symm] using p.fits f hf.mem
  have rest (g) (mg : g ∈ T) (ge : g ≠ e) (gf : g ≠ f) : c g ∈ L g := by
    simpa [J,ge,gf] using p.fits g mg
  rcases pe with em | ⟨ea,me⟩
  · obtain ⟨fb,mf⟩ := pf.resolve_left (fun fm => distinct (em.trans fm.symm))
    have valid : Paint D (T.erase e) L c := by
      refine ⟨(p.sub (erase_subset e T)).proper,?_⟩
      intro g mg
      obtain ⟨ge,gt⟩ := mem_erase.mp mg
      by_cases gf : g = f
      · rwa [gf]
      exact rest g gt ge gf
    obtain ⟨d,q,same⟩ := he.repair hl valid costL
    exact ⟨d,q,.inr (by rwa [same f (mem_erase.mpr ⟨ne.symm,hf.mem⟩)])⟩
  have valid : Paint D (T.erase f) L c := by
    refine ⟨(p.sub (erase_subset f T)).proper,?_⟩
    intro g mg
    obtain ⟨gf,gt⟩ := mem_erase.mp mg
    by_cases ge : g = e
    · rwa [ge]
    exact rest g gt ge gf
  obtain ⟨d,q,same⟩ := hf.repair hl valid costR
  exact ⟨d,q,.inl (by rwa [same e (mem_erase.mpr ⟨ne,he.mem⟩)])⟩

theorem Stubs.boundary (p : Stubs D T w u z r e f) (h : Board D S k)
    (ih : Smaller V S k) (su : T ⊂ S) (wu : Link D S w u) (hk : 2 ≤ k)
    (hl : Supply T L k) (A B C : Finset ℕ) (ha : 3 ≤ #A) (hb : 3 ≤ #B) (hc : 3 ≤ #C) :
    ∃ c, Paint D T L c ∧ Palette.Triangle A B C (c e) (c f) := by
  have diff : ∀ J, Supply T J k → ∃ c, Paint D T J c ∧ c e ≠ c f :=
    fun _ => p.distinct h ih su wu hk
  rcases Palette.triangle ha hb hc with all | ⟨a,b,good⟩
  · obtain ⟨c,q,ne⟩ := diff L hl
    exact ⟨c,q,all _ _ ne⟩
  have cost (x y : V) (g : E) (sub : star D T x ⊆ {g}) :
      Finset.card (star D T x) + #(star D T y) ≤ k + 1 := by
    have low := (card_le_card sub).trans (card_singleton g).le
    have hi := (h.sub su.1).bound y
    omega
  obtain ⟨c,q,no⟩ := avoid_pair p.left p.right p.ne hl (cost _ _ _ p.singleL)
    (cost _ _ _ p.singleR) diff a b
  exact ⟨c,q,good _ _ no⟩

end ThinGraph

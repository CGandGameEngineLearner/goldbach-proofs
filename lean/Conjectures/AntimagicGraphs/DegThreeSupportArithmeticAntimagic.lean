import Mathlib

/- Inspired by Mora and Tey (2024), arXiv:2405.05375.
We use edge-disjoint maximal trails without pruning. A finite stabilization
argument determines where the reserved leaf edges go in the low block. -/
namespace TrailWeights
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z : V} {e f : Sym2 V} {P U R : Finset (Sym2 V)}

lemma inc : e ∈ G.incidenceFinset x ↔ e ∈ G.edgeFinset ∧ x ∈ e := by
  rw [G.incidenceFinset_eq_filter, Finset.mem_filter]

lemma unique_inc (d : G.degree x = 1) (he : e ∈ G.incidenceFinset x)
    (hf : f ∈ G.incidenceFinset x) : e = f := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((G.card_incidenceFinset_eq_degree x).trans d)
  simp [ha] at he hf
  exact he.trans hf.symm

lemma two_inc (d : G.degree x = 2) (he : e ∈ G.incidenceFinset x)
    (hf : f ∈ G.incidenceFinset x) (hne : e ≠ f) : G.incidenceFinset x = {e, f} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)
  · rw [G.card_incidenceFinset_eq_degree, d]; simp [hne]

lemma same_end (he : x ∈ e) (hf : x ∈ f) (ke : y ∈ e) (kf : y ∈ f)
    (hne : e ≠ f) : x = y := by
  by_contra h
  exact hne (((Sym2.mem_and_mem_iff h).mp ⟨he, ke⟩).trans
    ((Sym2.mem_and_mem_iff h).mp ⟨hf, kf⟩).symm)

lemma propagate (conn : G.Connected) {p : V → Prop} (hx : p x)
    (step : ∀ u v, p u → G.Adj u v → p v) (v : V) : p v := by
  obtain ⟨w⟩ := conn.preconnected x v
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (step _ _ hx h)

lemma leaf_unique (conn : G.Connected) (size : 3 ≤ Fintype.card V)
    (hx : G.degree x = 1) (hy : G.degree y = 1)
    (he : e ∈ G.incidenceFinset x) (hf : e ∈ G.incidenceFinset y) : x = y := by
  by_contra h
  have ee := (Sym2.mem_and_mem_iff h).mp ⟨(inc.mp he).2, (inc.mp hf).2⟩
  have all : ∀ v : V, v = x ∨ v = y := by
    apply propagate conn (p := fun v => v = x ∨ v = y) (x := x) (Or.inl rfl)
    intro u v hu ha
    have hv : s(u,v) ∈ G.incidenceFinset u :=
      mem_incidenceFinset.mpr ((G.mem_incidenceSet u v).mpr ha)
    have eq : s(u,v) = e := by
      rcases hu with rfl | rfl
      · exact unique_inc hx hv he
      · exact unique_inc hy hv hf
    exact Sym2.mem_iff.mp (show v ∈ s(x,y) by rw [← ee, ← eq]; simp)
  have sub : (Finset.univ : Finset V) ⊆ {x,y} := by
    intro v _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using all v
  have c := Finset.card_le_card sub
  simp [h] at c
  omega

def Touch (U : Finset (Sym2 V)) (x : V) := ∃ e ∈ U, x ∈ e

lemma touch_some (h : U.Nonempty) : ∃ x, Touch U x := by
  obtain ⟨e, he⟩ := h
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨u, _, he, by simp⟩

structure Reserve (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V)) : Prop where
  sub : P ⊆ G.edgeFinset
  form : ∀ e ∈ P, ∃ x y, 3 ≤ G.degree x ∧ G.degree y = 1 ∧ e = s(x,y)
  one : ∀ x, 3 ≤ G.degree x → ∃! e, e ∈ P ∧ x ∈ e

lemma reserve_exists (hs : ∀ x, 3 ≤ G.degree x → ∃ y, G.Adj x y ∧ G.degree y = 1) :
    ∃ P, Reserve G P := by
  let H := {x : V | 3 ≤ G.degree x}
  choose g hg using fun x : H => hs x x.2
  let P := Finset.univ.image fun x : H => s((x : V),g x)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (hg x).1
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨x, g x, x.2, (hg x).2, rfl⟩
  · intro x hx
    let z : H := ⟨x,hx⟩
    refine ⟨s(x,g z), ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, by simp⟩, ?_⟩
    rintro e ⟨he, hm⟩
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    rcases Sym2.mem_iff.mp hm with h | h
    · have hw : w = z := Subtype.ext h.symm
      rw [hw]
    · rw [h, (hg w).2] at hx
      omega

lemma Reserve.ends (p : Reserve G P) (he : e ∈ P) (hx : x ∈ e) :
    3 ≤ G.degree x ∨ G.degree x = 1 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := p.form e he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact Or.inl hu
  · exact Or.inr hv

lemma Reserve.large (p : Reserve G P) (hx : 2 ≤ G.degree x) :
    2 ≤ (G.incidenceFinset x \ P).card := by
  by_cases d : 3 ≤ G.degree x
  · obtain ⟨e, ⟨he,hx'⟩, u⟩ := p.one x d
    have hs : (G.incidenceFinset x).erase e ⊆ G.incidenceFinset x \ P := by
      intro f hf
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hf
      exact Finset.mem_sdiff.mpr ⟨hm, fun h => hn (u f ⟨h,(inc.mp hm).2⟩)⟩
    apply le_trans _ (Finset.card_le_card hs)
    rw [Finset.card_erase_of_mem (inc.mpr ⟨p.sub he,hx'⟩), G.card_incidenceFinset_eq_degree]
    omega
  · have h : G.incidenceFinset x ⊆ G.incidenceFinset x \ P := by
      intro e he
      exact Finset.mem_sdiff.mpr ⟨he, fun hp => by
        have := p.ends hp (inc.mp he).2
        omega⟩
    exact le_trans (by rwa [G.card_incidenceFinset_eq_degree]) (Finset.card_le_card h)

lemma Reserve.bridge (p : Reserve G P) (conn : G.Connected)
    (us : U ⊆ G.edgeFinset \ P) (un : U.Nonempty)
    (rn : ((G.edgeFinset \ P) \ U).Nonempty) :
    ∃ x, Touch U x ∧ Touch ((G.edgeFinset \ P) \ U) x := by
  by_contra! h
  obtain ⟨x,hx⟩ := touch_some un
  obtain ⟨w,ew,hw,hw'⟩ := touch_some rn
  have uinc : ∀ v, Touch U v → ∃ e ∈ G.incidenceFinset v, e ∉ P := by
    rintro v ⟨e, he, hv⟩
    obtain ⟨he1,he2⟩ := Finset.mem_sdiff.mp (us he)
    exact ⟨e, inc.mpr ⟨he1,hv⟩, he2⟩
  let A := fun v => Touch U v ∨ (G.degree v = 1 ∧ ∃ y, Touch U y ∧ s(v,y) ∈ P)
  have all : ∀ v, A v := by
    apply propagate conn (x := x) (p := A) (Or.inl hx)
    intro u v hu huv
    have hi : s(u,v) ∈ G.incidenceFinset u :=
      mem_incidenceFinset.mpr ((G.mem_incidenceSet u v).mpr huv)
    rcases hu with hu | ⟨d, y, hy, he⟩
    · by_cases hp : s(u,v) ∈ P
      · obtain ⟨f,hf,hf'⟩ := uinc u hu
        have nd : G.degree u ≠ 1 := by
          intro d
          exact hf' ((unique_inc d hi hf) ▸ hp)
        obtain ⟨a,b,_,db,hab⟩ := p.form _ hp
        have eq : v = b := by
          rcases Sym2.mem_iff.mp (show b ∈ s(u,v) by rw [hab]; simp) with hh | hh
          · exact False.elim (nd (hh ▸ db))
          · exact hh.symm
        exact Or.inr ⟨eq.symm ▸ db, u,hu,Sym2.eq_swap ▸ hp⟩
      · have m : s(u,v) ∈ U := by
          by_contra m
          exact h u hu ⟨_, Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(inc.mp hi).1,hp⟩,m⟩, by simp⟩
        exact Or.inl ⟨_,m,by simp⟩
    · have eq := unique_inc d hi (inc.mpr ⟨p.sub he, by simp⟩)
      have e' : v = y := (Sym2.mem_iff.mp (show v ∈ s(u,y) by rw [← eq]; simp)).resolve_left huv.ne.symm
      exact Or.inl (e'.symm ▸ hy)
  rcases all w with hu | ⟨d,y,_,he⟩
  · exact h w hu ⟨ew,hw,hw'⟩
  · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1
    exact hn ((unique_inc d (inc.mpr ⟨p.sub he, by simp⟩) (inc.mpr ⟨hm,hw'⟩)) ▸ he)

variable {L K J : List (Sym2 V)} {u v w : V}

inductive Trip (R : Finset (Sym2 V)) : V → List (Sym2 V) → V → Prop
  | nil (x : V) : Trip R x [] x
  | step {x y z : V} {l : List (Sym2 V)} : s(x,y) ∈ R → s(x,y) ∉ l →
      Trip R y l z → Trip R x (s(x,y) :: l) z

def Pair (L : List (Sym2 V)) (x : V) :=
  ∃ l e f r, L = l ++ e :: f :: r ∧ x ∈ e ∧ x ∈ f

lemma Trip.sub (h : Trip R u L v) : L.toFinset ⊆ R := by
  induction h with
  | nil => simp
  | step he _ _ ih => rw [List.toFinset_cons]; exact Finset.insert_subset he ih

lemma Trip.nd (h : Trip R u L v) : L.Nodup := by
  induction h with
  | nil => simp
  | step _ hn _ ih => exact List.nodup_cons.mpr ⟨hn,ih⟩

lemma Trip.extend (h : Trip R u L v) (he : s(v,w) ∈ R) (hn : s(v,w) ∉ L) :
    Trip R u (L ++ [s(v,w)]) w := by
  induction h with
  | nil => exact .step he (by simp) (.nil _)
  | step ha hb _ ih =>
    simp only [List.mem_cons, not_or] at hn
    exact .step ha (by simp [hb, Ne.symm hn.1]) (ih he hn.2)

lemma Trip.first (h : Trip R u L v) (n : L ≠ []) : ∃ e l, L = e :: l ∧ u ∈ e := by
  cases h with
  | nil => contradiction
  | step _ _ _ => exact ⟨_,_,rfl,by simp⟩

lemma Trip.last (h : Trip R u L v) (n : L ≠ []) :
    ∃ y l, L = l ++ [s(y,v)] ∧ s(y,v) ∈ R ∧ Trip R u l y := by
  induction h with
  | nil => contradiction
  | @step a b c l ha hn ht ih =>
    by_cases hl : l = []
    · subst l
      cases ht
      exact ⟨_,[],rfl,ha,.nil _⟩
    obtain ⟨y,r,rfl,hy,hr⟩ := ih hl
    exact ⟨y,_,rfl,hy,.step ha (fun m => hn (List.mem_append_left _ m)) hr⟩

lemma Trip.locate (h : Trip R u L v) (ne : x ≠ u) (m : e ∈ L) (i : x ∈ e) :
    Pair L x ∨ (x = v ∧ ∃ l, L = l ++ [e]) := by
  induction h with
  | nil => simp at m
  | @step a b c l _ _ ht ih =>
    have mid (eq : x = b) : Pair (s(a,b) :: l) x ∨
        (x = c ∧ ∃ r, s(a,b) :: l = r ++ [s(a,b)]) := by
      by_cases hl : l = []
      · subst l
        cases ht
        exact Or.inr ⟨eq,[],rfl⟩
      obtain ⟨f,r,hf,hb⟩ := ht.first hl
      subst l
      exact Or.inl ⟨[],_,_,_,rfl,by simp [eq],eq.symm ▸ hb⟩
    rcases List.mem_cons.mp m with rfl | hm
    · exact mid ((Sym2.mem_iff.mp i).resolve_left ne)
    by_cases eq : x = b
    · rcases mid eq with hp | ⟨_,r,hr⟩
      · exact Or.inl hp
      · obtain ⟨f,t,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hm)
        obtain ⟨g,t',h',hg⟩ := ht.first (by simp)
        rw [List.cons.inj h' |>.1]
        exact Or.inl ⟨[],_,_,_,rfl,by simp [eq],eq.symm ▸ hg⟩
    rcases ih eq hm with ⟨r,f,g,t,hr,hf,hg⟩ | ⟨hx,r,hr⟩
    · exact Or.inl ⟨s(a,b)::r,f,g,t,by rw [hr]; rfl,hf,hg⟩
    · exact Or.inr ⟨hx,s(a,b)::r,by rw [hr]; rfl⟩

lemma max_trip (t : Touch R u) :
    ∃ v L, Trip R u L v ∧ L ≠ [] ∧ ∀ e ∈ R, v ∈ e → e ∈ L := by
  classical
  let B (n : ℕ) := ∃ v l, Trip R u l v ∧ l.length = n
  have bound : ∀ {v l}, Trip R u l v → l.length ≤ R.card := by
    intro v l h
    rw [← List.toFinset_card_of_nodup h.nd]
    exact Finset.card_le_card h.sub
  obtain ⟨v,l,ht,hl⟩ := Nat.findGreatest_spec (P := B) (Nat.zero_le R.card)
    ⟨u,[],.nil _,rfl⟩
  have done : ∀ e ∈ R, v ∈ e → e ∈ l := by
    intro e he hv
    have eq := Sym2.other_spec hv
    by_contra hn
    have h' := ht.extend (w := Sym2.Mem.other hv) (eq.symm ▸ he) (eq.symm ▸ hn)
    have le := Nat.le_findGreatest (P := B) (bound h') ⟨_,_,h',rfl⟩
    simp only [List.length_append, List.length_singleton] at le
    omega
  refine ⟨v,l,ht,?_,done⟩
  intro h
  subst l
  cases ht
  obtain ⟨e,he,hu⟩ := t
  exact List.not_mem_nil (done e he hu)

lemma Trip.cover (h : Trip ((G.edgeFinset \ P) \ U) u L v)
    (done : ∀ e ∈ (G.edgeFinset \ P) \ U, v ∈ e → e ∈ L)
    (p : Reserve G P) (i : Touch L.toFinset x) (d : 2 ≤ G.degree x)
    (nu : x ≠ u) (old : ¬ Touch U x) : Pair L x := by
  obtain ⟨e,he,hx⟩ := i
  rcases h.locate nu (List.mem_toFinset.mp he) hx with hp | ⟨rfl,l,hl⟩
  · exact hp
  obtain ⟨f,hf,ne⟩ := Finset.exists_mem_ne (p.large d) e
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨hg,hi⟩ := inc.mp hm
  have mf := done f (Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hg,hn⟩, fun s => old ⟨f,s,hi⟩⟩) hi
  rcases h.locate nu mf hi with hp | ⟨_,r,hr⟩
  · exact hp
  have eq := congrArg List.getLast? (hl.symm.trans hr)
  simp at eq
  exact (ne eq.symm).elim

lemma pair_edges (nd : L.Nodup) (hs : L.toFinset ⊆ G.edgeFinset)
    (h : L = K ++ e :: f :: J) (he : x ∈ e) (hf : x ∈ f) :
    e ≠ f ∧ e ∈ G.incidenceFinset x ∧ f ∈ G.incidenceFinset x := by
  subst L
  have h' := (List.nodup_append.mp nd).2.1
  have ne := (List.nodup_cons.mp h').1
  exact ⟨fun eq => ne (by simp [eq]), inc.mpr ⟨hs (by simp),he⟩, inc.mpr ⟨hs (by simp),hf⟩⟩

lemma cycle_closed (h : Trip G.edgeFinset u L v) (n : L ≠ [])
    (done : ∀ e ∈ G.edgeFinset, v ∈ e → e ∈ L) (d : G.degree v = 2) : v = u := by
  by_contra ne
  obtain ⟨y,l,rfl,he,ht⟩ := h.last n
  have ny : v ≠ y := (G.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne.symm
  obtain ⟨f,hf,hn⟩ := Finset.exists_mem_ne
    (show 1 < (G.incidenceFinset v).card by rw [G.card_incidenceFinset_eq_degree, d]; decide) s(y,v)
  obtain ⟨hm,hi⟩ := inc.mp hf
  have ml := done f hm hi
  have mf : f ∈ l := (List.mem_append.mp ml).resolve_right (by simp [hn])
  obtain ⟨a,g,k,b,hl,hg,hk⟩ := (ht.locate ne mf hi).resolve_right (fun a => ny a.1)
  obtain ⟨h1,h2,h3⟩ := pair_edges ht.nd ht.sub hl hg hk
  have hc : s(y,v) ∈ G.incidenceFinset v := inc.mpr ⟨he,by simp⟩
  rw [two_inc d h2 h3 h1] at hc
  have no : s(y,v) ∉ l := by
    intro m
    exact (List.nodup_append.mp h.nd).2.2 _ m _ (by simp) rfl
  apply no
  rw [hl]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with hh | hh <;> simp [hh]

-- Alternation and the imbalance of each initial segment.
variable {B C : Finset (Sym2 V)} {b : Bool}

def cnt (B : Finset (Sym2 V)) (L : List (Sym2 V)) :=
  (L.filter fun e => e ∈ B).length

lemma cnt_eq (h : ∀ e ∈ L, e ∈ B ↔ e ∈ C) : cnt B L = cnt C L := by
  unfold cnt
  exact congrArg List.length (List.filter_congr fun e he => by simp [h e he])

lemma cnt_app (B : Finset (Sym2 V)) (L K : List (Sym2 V)) :
    cnt B (L ++ K) = cnt B L + cnt B K := by simp [cnt]

lemma cnt_hd (B : Finset (Sym2 V)) (e : Sym2 V) (L : List (Sym2 V)) :
    cnt B (e :: L) = cnt B L + if e ∈ B then 1 else 0 := by
  by_cases h : e ∈ B <;> simp [cnt,h]

lemma cnt_le (B : Finset (Sym2 V)) (L : List (Sym2 V)) : cnt B L ≤ L.length :=
  List.length_filter_le _ _

def paint : Bool → List (Sym2 V) → Finset (Sym2 V)
  | _, [] => ∅
  | true, e :: L => insert e (paint false L)
  | false, _ :: L => paint true L

lemma paint_sub (b : Bool) (L : List (Sym2 V)) : paint b L ⊆ L.toFinset := by
  induction L generalizing b with
  | nil => cases b <;> simp [paint]
  | cons e l ih =>
    rw [List.toFinset_cons]
    cases b
    · exact (ih _).trans (Finset.subset_insert _ _)
    · exact Finset.insert_subset_insert e (ih false)

lemma paint_head (b : Bool) (nd : (e :: L).Nodup) :
    e ∈ paint b (e :: L) ↔ b = true := by
  cases b
  · simp only [paint, Bool.false_eq_true, iff_false]
    exact fun he => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp (paint_sub _ _ he))
  · simp [paint]

lemma paint_tail (b : Bool) (nd : (e :: L).Nodup) (hf : f ∈ L) :
    f ∈ paint b (e :: L) ↔ f ∈ paint (!b) L := by
  have h : f ≠ e := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (eq ▸ hf)
  cases b <;> simp [paint,h]

lemma paint_pos (b : Bool) (nd : (K ++ e :: J).Nodup) :
    e ∈ paint b (K ++ e :: J) ↔ (K.length + b.toNat) % 2 = 1 := by
  induction K generalizing b with
  | nil => simp only [List.nil_append] at *
           rw [paint_head b nd]
           cases b <;> simp
  | cons f k ih =>
    rw [List.cons_append] at *
    rw [paint_tail b nd (by simp), ih _ (List.nodup_cons.mp nd).2, List.length_cons]
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega

lemma paint_cnt (b : Bool) (nd : (K ++ J).Nodup) :
    cnt (paint b (K ++ J)) K = (K.length + b.toNat) / 2 := by
  induction K generalizing b with
  | nil => cases b <;> simp [cnt]
  | cons e k ih =>
    rw [List.cons_append] at *
    simp only [cnt_hd, paint_head b nd]
    rw [cnt_eq (L := k) (C := paint (!b) (k ++ J))
      (fun _ h => paint_tail b nd (List.mem_append_left _ h)),
      ih _ (List.nodup_cons.mp nd).2, List.length_cons]
    cases b <;> simp <;> omega

lemma paint_all (b : Bool) (nd : L.Nodup) :
    cnt (paint b L) L = (L.length + b.toNat) / 2 := by
  simpa using paint_cnt b (K := L) (J := []) (by simpa using nd)

def Blend (L : List (Sym2 V)) (B : Finset (Sym2 V)) (x : V) :=
  ∃ l e f r, L = l ++ e :: f :: r ∧ x ∈ e ∧ x ∈ f ∧ (e ∈ B ↔ f ∉ B)

lemma paint_pair (b : Bool) (nd : L.Nodup) (h : Pair L x) :
    Blend L (paint b L) x := by
  obtain ⟨l,e,f,r,rfl,he,hf⟩ := h
  refine ⟨l,e,f,r,rfl,he,hf,?_⟩
  have h' := paint_pos b (K := l ++ [e]) (e := f) (J := r) (by simpa using nd)
  simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at h'
  rw [paint_pos b nd, h']
  omega

lemma paint_take (b : Bool) (nd : L.Nodup) (i : ℕ) :
    2 * cnt (paint b L) (L.take i) ≤ i + b.toNat := by
  have h := paint_cnt b (K := L.take i) (J := L.drop i) (by simpa using nd)
  rw [List.take_append_drop, List.length_take] at h
  omega

lemma Blend.touch (h : Blend L B x) : Touch B x := by
  obtain ⟨l,e,f,r,_,he,hf,hb⟩ := h
  by_cases b : f ∈ B
  · exact ⟨f,b,hf⟩
  · exact ⟨e,hb.mpr b,he⟩

lemma Blend.left (h : Blend L B x) (hc : ∀ e ∈ L, e ∉ C) (K : List (Sym2 V)) :
    Blend (L ++ K) (B ∪ C) x := by
  obtain ⟨l,e,f,r,rfl,he,hf,hb⟩ := h
  refine ⟨l,e,f,r ++ K,by simp,he,hf,?_⟩
  simp [hc e (by simp),hc f (by simp),hb]

lemma Blend.right (h : Blend K C x) (hb : ∀ e ∈ K, e ∉ B) (L : List (Sym2 V)) :
    Blend (L ++ K) (B ∪ C) x := by
  obtain ⟨l,e,f,r,rfl,he,hf,hc⟩ := h
  refine ⟨L ++ l,e,f,r,by simp,he,hf,?_⟩
  simp [hb e (by simp),hb f (by simp),hc]

def Free (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V)) :=
  ∃ x, G.degree x = 1 ∧ Touch (G.edgeFinset \ P) x

structure Scan (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) : Prop where
  sub : L.toFinset ⊆ G.edgeFinset \ P
  nd : L.Nodup
  bs : B ⊆ L.toFinset
  bal : ∀ i, 2 * cnt B (L.take i) ≤ i + 1
  tot : Free G P → 2 * cnt B L ≤ L.length
  pair : ∀ x, G.degree x = 2 → Touch L.toFinset x → Blend L B x
  hub : ∀ x, 3 ≤ G.degree x → Touch L.toFinset x → Touch B x
  leaf : ∀ x, G.degree x = 1 → ∀ e ∈ B, x ∈ e → ∃ l, L = e :: l

lemma Scan.graph (s : Scan G P L B) : L.toFinset ⊆ G.edgeFinset :=
  s.sub.trans Finset.sdiff_subset

lemma Scan.boundary (s : Scan G P L B) (i : Touch L.toFinset u)
    (j : Touch ((G.edgeFinset \ P) \ L.toFinset) u) : 3 ≤ G.degree u := by
  obtain ⟨g,hg,hi⟩ := j
  obtain ⟨hgm,hgn⟩ := Finset.mem_sdiff.mp hg
  have ig : g ∈ G.incidenceFinset u := inc.mpr ⟨(Finset.mem_sdiff.mp hgm).1,hi⟩
  have d : 1 < G.degree u := by
    rw [← G.card_incidenceFinset_eq_degree]
    obtain ⟨e,he,h⟩ := i
    exact Finset.one_lt_card.mpr ⟨e,inc.mpr ⟨s.graph he,h⟩,g,ig,fun eq => hgn (eq ▸ he)⟩
  by_contra! h
  have du : G.degree u = 2 := by omega
  obtain ⟨l,e,f,r,hl,he,hf,_⟩ := s.pair u du i
  obtain ⟨ne,ie,if'⟩ := pair_edges s.nd s.graph hl he hf
  rw [two_inc du ie if' ne] at ig
  apply hgn
  rw [hl]
  simp only [Finset.mem_insert,Finset.mem_singleton] at ig
  rcases ig with heq | heq <;> simp [heq]

lemma extend_balance (s : Scan G P L B) (nd : K.Nodup)
    (dj : ∀ e ∈ K, e ∉ L) (flag : b = true → Free G P ∨ L = []) :
    ∀ i, 2 * cnt (B ∪ paint b K) ((L ++ K).take i) ≤ i + 1 := by
  have left : ∀ l : List (Sym2 V), (∀ e ∈ l, e ∈ L) →
      cnt (B ∪ paint b K) l = cnt B l := by
    refine fun l h => cnt_eq fun e he => ?_
    have ne : e ∉ paint b K := fun m =>
      dj e (List.mem_toFinset.mp (paint_sub _ _ m)) (h e he)
    simp [ne]
  have right : ∀ i, cnt (B ∪ paint b K) (K.take i) = cnt (paint b K) (K.take i) := by
    refine fun i => cnt_eq fun e he => ?_
    have ne : e ∉ B := fun m => dj e (List.mem_of_mem_take he) (List.mem_toFinset.mp (s.bs m))
    simp [ne]
  intro i
  by_cases h : i ≤ L.length
  · rw [List.take_append_of_le_length h, left _ (fun _ => List.mem_of_mem_take)]
    exact s.bal i
  rw [List.take_append, List.take_of_length_le (by omega : L.length ≤ i), cnt_app,
    left _ (fun _ m => m), right]
  have hr := paint_take b nd (i - L.length)
  cases b
  · have hl := s.bal L.length
    rw [List.take_of_length_le le_rfl] at hl
    simp only [Bool.toNat_false] at hr
    omega
  · have hl : 2 * cnt B L ≤ L.length := by
      rcases flag rfl with f|e
      · exact s.tot f
      · simp [e,cnt]
    simp only [Bool.toNat_true] at hr
    omega

lemma extend_total (s : Scan G P L B) (nd : K.Nodup)
    (dj : ∀ e ∈ K, e ∉ L) (flag : Free G P → (b = true ↔ K.length % 2 = 0))
    (fr : Free G P) : 2 * cnt (B ∪ paint b K) (L ++ K) ≤ (L ++ K).length := by
  have left : cnt (B ∪ paint b K) L = cnt B L := by
    refine cnt_eq fun e he => ?_
    have ne : e ∉ paint b K := fun m => dj e (List.mem_toFinset.mp (paint_sub _ _ m)) he
    simp [ne]
  have right : cnt (B ∪ paint b K) K = cnt (paint b K) K := by
    refine cnt_eq fun e he => ?_
    have ne : e ∉ B := fun m => dj e he (List.mem_toFinset.mp (s.bs m))
    simp [ne]
  rw [cnt_app,left,right,paint_all b nd,List.length_append]
  have h := s.tot fr
  have k := flag fr
  cases b <;> simp at k ⊢ <;> omega

lemma extend_leaf (s : Scan G P L B) (t : Trip ((G.edgeFinset \ P) \ L.toFinset) u K v)
    (start : G.degree u = 1 → L = [])
    (flag : Free G P → (b = true ↔ K.length % 2 = 0))
    (d : G.degree x = 1) (he : e ∈ B ∪ paint b K) (hx : x ∈ e) :
    ∃ l, L ++ K = e :: l := by
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨l,hl⟩ := s.leaf x d e h hx
    exact ⟨l ++ K,by rw [hl]; rfl⟩
  have hm := paint_sub _ _ h
  have gs : K.toFinset ⊆ G.edgeFinset :=
    (t.sub.trans Finset.sdiff_subset).trans Finset.sdiff_subset
  have fr : Free G P := ⟨x,d,e,(Finset.mem_sdiff.mp (t.sub hm)).1,hx⟩
  have i : e ∈ G.incidenceFinset x := inc.mpr ⟨gs hm,hx⟩
  by_cases eq : x = u
  · subst x
    obtain ⟨f,l,hl,hf⟩ := t.first (List.ne_nil_of_mem (List.mem_toFinset.mp hm))
    have h' := unique_inc d (inc.mpr ⟨gs (by simp [hl] : f ∈ K.toFinset),hf⟩) i
    exact ⟨l,by simp [start d,hl,h']⟩
  rcases t.locate eq (List.mem_toFinset.mp hm) hx with ⟨l,f,g,r,hl,hf,hg⟩ | ⟨_,l,hl⟩
  · obtain ⟨ne,fi,gi⟩ := pair_edges t.nd gs hl hf hg
    exact (ne (unique_inc d fi gi)).elim
  · have nd := t.nd
    rw [hl, paint_pos b (J := []) (hl ▸ nd)] at h
    have fl := flag fr
    rw [hl,List.length_append,List.length_singleton] at fl
    cases b <;> simp at fl h <;> omega

lemma scan_extend (p : Reserve G P) (s : Scan G P L B)
    (t : Trip ((G.edgeFinset \ P) \ L.toFinset) u K v) (n : K ≠ [])
    (done : ∀ e ∈ (G.edgeFinset \ P) \ L.toFinset, v ∈ e → e ∈ K)
    (start : G.degree u ≠ 2)
    (lo : G.degree u = 1 → L = [])
    (hi : 3 ≤ G.degree u → Touch L.toFinset u ∨ (L = [] ∧ ¬ Free G P)) :
    ∃ C, Scan G P (L ++ K) C := by
  classical
  let b : Bool := if Free G P then decide (K.length % 2 = 0) else decide (L = [])
  have fl : Free G P → (b = true ↔ K.length % 2 = 0) := by
    intro fr
    simp [b,fr]
  have fl' : b = true → Free G P ∨ L = [] := by
    by_cases fr : Free G P <;> simp [b,fr]
  have dj : ∀ e ∈ K, e ∉ L := by
    intro e he h
    exact (Finset.mem_sdiff.mp (t.sub (List.mem_toFinset.mpr he))).2 (List.mem_toFinset.mpr h)
  have split : ∀ x, Touch (L ++ K).toFinset x → ¬ Touch L.toFinset x → Touch K.toFinset x := by
    rintro x ⟨e,he,hx⟩ hn
    rw [List.toFinset_append] at he
    exact ⟨e,(Finset.mem_union.mp he).resolve_left (fun m => hn ⟨_,m,hx⟩),hx⟩
  refine ⟨B ∪ paint b K,?_,?_,?_,extend_balance s t.nd dj fl',extend_total s t.nd dj fl,?_,?_,
    fun _ => fun d e he hx => extend_leaf s t lo fl d he hx⟩
  · rw [List.toFinset_append]
    exact Finset.union_subset s.sub (t.sub.trans Finset.sdiff_subset)
  · exact List.nodup_append.mpr ⟨s.nd,t.nd,fun a ha c hc eq => dj c hc (eq ▸ ha)⟩
  · rw [List.toFinset_append]
    exact Finset.union_subset_union s.bs (paint_sub _ _)
  · intro x d hx
    by_cases old : Touch L.toFinset x
    · exact (s.pair x d old).left
        (fun e he h => dj e (List.mem_toFinset.mp (paint_sub _ _ h)) he) K
    have h := t.cover done p (split x hx old) d.ge (fun eq => start (eq ▸ d)) old
    exact (paint_pair b t.nd h).right
      (fun e he h => dj e he (List.mem_toFinset.mp (s.bs h))) L
  · intro x d hx
    by_cases old : Touch L.toFinset x
    · obtain ⟨e,he,hm⟩ := s.hub x d old
      exact ⟨e,Finset.mem_union_left _ he,hm⟩
    have hh : Touch (paint b K) x := by
      by_cases eq : x = u
      · subst x
        obtain ⟨em,nf⟩ := (hi d).resolve_left old
        obtain ⟨e,l,hl,he⟩ := t.first n
        refine ⟨e,?_,he⟩
        rw [hl,paint_head _ (hl ▸ t.nd)]
        simp [b,nf,em]
      exact (paint_pair b t.nd (t.cover done p (split x hx old) (by omega) eq old)).touch
    obtain ⟨e,he,hm⟩ := hh
    exact ⟨e,Finset.mem_union_right _ he,hm⟩

lemma full_scan (p : Reserve G P) (conn : G.Connected)
    (case' : Free G P ∨ ∃ x, 3 ≤ G.degree x) :
    ∃ L B, Scan G P L B ∧ L.toFinset = G.edgeFinset \ P := by
  classical
  let A (k : ℕ) := ∃ L B, Scan G P L B ∧ L.length = k
  have start : A 0 := by
    refine ⟨[],∅,?_,rfl⟩
    constructor <;> simp [cnt,Touch]
  obtain ⟨L,B,s,hl⟩ := Nat.findGreatest_spec (P := A)
    (Nat.zero_le G.edgeFinset.card) start
  refine ⟨L,B,s,?_⟩
  by_contra ne
  have rn : ((G.edgeFinset \ P) \ L.toFinset).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => ne (Finset.Subset.antisymm s.sub h))
  have init : ∃ u, Touch ((G.edgeFinset \ P) \ L.toFinset) u ∧ G.degree u ≠ 2 ∧
      (G.degree u = 1 → L = []) ∧
      (3 ≤ G.degree u → Touch L.toFinset u ∨ (L = [] ∧ ¬ Free G P)) := by
    by_cases em : L = []
    · rw [em,List.toFinset_nil,Finset.sdiff_empty]
      by_cases fr : Free G P
      · obtain ⟨u,d,hu⟩ := fr
        exact ⟨u,hu,by omega,fun _ => rfl,by omega⟩
      obtain ⟨u,du⟩ := case'.resolve_left fr
      obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
        (p.large (x := u) (by omega)))
      obtain ⟨hm,hp⟩ := Finset.mem_sdiff.mp he
      obtain ⟨hg,hx⟩ := inc.mp hm
      exact ⟨u,⟨e,Finset.mem_sdiff.mpr ⟨hg,hp⟩,hx⟩,by omega,fun _ => rfl,fun _ => Or.inr ⟨rfl,fr⟩⟩
    · obtain ⟨u,hu,hv⟩ := p.bridge conn s.sub (by simpa using em) rn
      have du := s.boundary hu hv
      exact ⟨u,hv,by omega,by omega,fun _ => Or.inl hu⟩
  obtain ⟨u,hu,h2,h1,h3⟩ := init
  obtain ⟨v,K,t,n,done⟩ := max_trip hu
  obtain ⟨C,s'⟩ := scan_extend p s t n done h2 h1 h3
  have bound := Finset.card_le_card s'.graph
  rw [List.toFinset_card_of_nodup s'.nd] at bound
  have le := Nat.le_findGreatest (P := A) bound ⟨_,_,s',rfl⟩
  rw [List.length_append] at le
  have := List.length_pos_iff.mpr n
  omega

-- Ranks in the two blocks.
section Ranks
variable {α : Type} [LinearOrder α] {k : Sym2 V → α}

def place (U : Finset (Sym2 V)) (k : Sym2 V → α) (e : Sym2 V) :=
  (U.filter fun f => k f < k e).card

lemma place_mono (U : Finset (Sym2 V)) (h : k e ≤ k f) : place U k e ≤ place U k f := by
  apply Finset.card_le_card
  intro g hg
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨a,b.trans_le h⟩

lemma place_lt (he : e ∈ U) (h : k e < k f) : place U k e < place U k f := by
  apply Finset.card_lt_card
  constructor
  · intro g hg
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨a,b.trans h⟩
  · intro sub
    exact lt_irrefl (k e) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨he,h⟩))).2

lemma place_bound (k : Sym2 V → α) (he : e ∈ U) : place U k e < U.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _, fun h => lt_irrefl _ (Finset.mem_filter.mp (h he)).2⟩

lemma place_inj (he : e ∈ U) (hf : f ∈ U) (h : place U k e = place U k f) :
    k e = k f := by
  rcases lt_trichotomy (k e) (k f) with l | l | l
  · exact ((place_lt he l).ne h).elim
  · exact l
  · exact ((place_lt hf l).ne h.symm).elim

end Ranks

def tick (L : List (Sym2 V)) (B : Finset (Sym2 V)) := place B L.idxOf

lemma count_card (B : Finset (Sym2 V)) (nd : L.Nodup) :
    cnt B L = (L.toFinset.filter (fun e => e ∈ B)).card := by
  unfold cnt
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simp

lemma Scan.tick_eq (s : Scan G P L B) (e : Sym2 V) :
    tick L B e = cnt B (L.take (L.idxOf e)) := by
  rw [count_card B (s.nd.sublist (List.take_sublist _ _))]
  unfold tick place
  congr 1
  ext f
  simp only [Finset.mem_filter,List.mem_toFinset]
  by_cases h : f ∈ B
  · rw [List.mem_take_iff_idxOf_lt (List.mem_toFinset.mp (s.bs h))]
    tauto
  · tauto

lemma split_info (nd : L.Nodup) (h : L = K ++ e :: J) :
    L.idxOf e = K.length ∧ L.take (L.idxOf e) = K ∧ e ∈ L := by
  subst L
  have hm : e ∉ K := fun m => (List.nodup_append.mp nd).2.2 _ m e (by simp) rfl
  rw [List.idxOf_append_of_notMem hm]
  simp

lemma Scan.adjacent (s : Scan G P L B) (h : L = K ++ e :: f :: J) :
    L.idxOf f = L.idxOf e + 1 ∧
    tick L B f = tick L B e + (if e ∈ B then 1 else 0) := by
  obtain ⟨ie,te,_⟩ := split_info s.nd h
  obtain ⟨ifi,tf,_⟩ := split_info s.nd
    (show L = (K ++ [e]) ++ f :: J by simp [h])
  rw [s.tick_eq,s.tick_eq,te,tf,cnt_app,cnt_hd]
  simp [ifi,ie,cnt]

structure Layout (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) : Prop extends Scan G P L B where
  res : Reserve G P
  all : L.toFinset = G.edgeFinset \ P

def low (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V)) :=
  G.edgeFinset \ B

lemma Layout.big (s : Layout G P L B) : B ⊆ G.edgeFinset := s.bs.trans s.graph

lemma Layout.small (s : Layout G P L B) : P ⊆ low G B := by
  intro e he
  exact Finset.mem_sdiff.mpr ⟨s.res.sub he,fun h => (Finset.mem_sdiff.mp (s.sub (s.bs h))).2 he⟩

lemma Layout.ord (s : Layout G P L B) (he : e ∈ G.edgeFinset) (hn : e ∉ P) : e ∈ L :=
  List.mem_toFinset.mp (s.all.symm ▸ Finset.mem_sdiff.mpr ⟨he,hn⟩)

lemma Layout.nt (s : Layout G P L B) (he : e ∈ L) : e ∉ P :=
  (Finset.mem_sdiff.mp (s.sub (List.mem_toFinset.mpr he))).2

lemma Layout.big_at (s : Layout G P L B) (d : 3 ≤ G.degree x) : Touch B x := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (s.res.large (x := x) (by omega)))
  obtain ⟨hm,hp⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hg,hx⟩ := inc.mp hm
  exact s.hub _ d ⟨e,List.mem_toFinset.mpr (s.ord hg hp),hx⟩

lemma Reserve.owns (p : Reserve G P) (he : e ∈ P) :
    ∃! x, 3 ≤ G.degree x ∧ x ∈ e := by
  obtain ⟨u,v,hu,hv,rfl⟩ := p.form _ he
  refine ⟨u,⟨hu,by simp⟩,?_⟩
  rintro x ⟨d,hx⟩
  exact (Sym2.mem_iff.mp hx).resolve_right (fun eq => by rw [eq,hv] at d; omega)

noncomputable def rest (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    Finset (Sym2 V) := by
  classical
  exact if h : ∃ x, 3 ≤ G.degree x ∧ x ∈ e then (G.incidenceFinset h.choose).erase e else ∅

lemma Reserve.rest_eq (p : Reserve G P) (he : e ∈ P) (d : 3 ≤ G.degree x) (hx : x ∈ e) :
    rest G e = (G.incidenceFinset x).erase e := by
  have h := (p.owns he).exists
  unfold rest
  rw [dite_eq_left h,(p.owns he).unique h.choose_spec ⟨d,hx⟩]

lemma Reserve.rest_sub (p : Reserve G P) (he : e ∈ P) : rest G e ⊆ G.edgeFinset \ P := by
  obtain ⟨x,d,hx⟩ := (p.owns he).exists
  rw [p.rest_eq he d hx]
  intro f hf
  obtain ⟨ne,hf'⟩ := Finset.mem_erase.mp hf
  obtain ⟨hm,hi⟩ := inc.mp hf'
  exact Finset.mem_sdiff.mpr ⟨hm,fun m => ne ((p.one x d).unique ⟨m,hi⟩ ⟨he,hx⟩)⟩

noncomputable section
variable {a d : ℝ} {r r' : Sym2 V → ℕ}

def label (G : SimpleGraph V) [DecidableRel G.Adj] (L : List (Sym2 V))
    (B : Finset (Sym2 V)) (r : Sym2 V → ℕ) (e : Sym2 V) :=
  if e ∈ B then (low G B).card + tick L B e else r e

def wt (a d : ℝ) (n : ℕ) := a + (n : ℝ) * d

def line (G : SimpleGraph V) [DecidableRel G.Adj] (L : List (Sym2 V))
    (B : Finset (Sym2 V)) (a d : ℝ) (e : Sym2 V) :=
  wt a d ((low G B).card + tick L B e) - d

def priority (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) (a d : ℝ) (r : Sym2 V → ℕ) (e : Sym2 V) :=
  if e ∈ P then ∑ f ∈ rest G e, wt a d (label G L B r f) else line G L B a d e

def serial (P : Finset (Sym2 V)) (L : List (Sym2 V)) (e : Sym2 V) :=
  if e ∈ P then (Fintype.equivFin (Sym2 V) e).val else Fintype.card (Sym2 V) + L.idxOf e

def key (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) (a d : ℝ) (r : Sym2 V → ℕ) (e : Sym2 V) :=
  toLex (priority G P L B a d r e, serial P L e)

def orderLow (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) (a d : ℝ) (r : Sym2 V → ℕ) :=
  place (low G B) (key G P L B a d r)

lemma key_lt : key G P L B a d r e < key G P L B a d r f ↔
    priority G P L B a d r e < priority G P L B a d r f ∨
      priority G P L B a d r e = priority G P L B a d r f ∧ serial P L e < serial P L f :=
  Prod.Lex.toLex_lt_toLex

lemma serial_before (L : List (Sym2 V)) (he : e ∈ P) (hf : f ∉ P) :
    serial P L e < serial P L f := by
  simp only [serial,ite_eq_left he,ite_eq_right hf]
  exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)

lemma Layout.key_inj (s : Layout G P L B) (he : e ∈ G.edgeFinset) (_hf : f ∈ G.edgeFinset)
    (eq : key G P L B a d r e = key G P L B a d r f) : e = f := by
  have h : serial P L e = serial P L f := congrArg Prod.snd (toLex.injective eq)
  by_cases ep : e ∈ P <;> by_cases fp : f ∈ P
  · simp only [serial,ite_eq_left ep,ite_eq_left fp] at h
    exact (Fintype.equivFin _).injective (Fin.ext h)
  · exact ((serial_before L ep fp).ne h).elim
  · exact ((serial_before L fp ep).ne h.symm).elim
  · simp only [serial,ite_eq_right ep,ite_eq_right fp, Nat.add_left_cancel_iff] at h
    exact (List.idxOf_inj (s.ord he ep)).mp h

lemma wt_pos (ha : 0 < a) (hd : 0 < d) (n : ℕ) : 0 < wt a d n := by
  exact add_pos_of_pos_of_nonneg ha (mul_nonneg (Nat.cast_nonneg n) hd.le)

lemma wt_strict (a : ℝ) (hd : 0 < d) : StrictMono (wt a d) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) _

lemma line_strict (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : ℝ) (hd : 0 < d) (h : tick L B e < tick L B f) :
    line G L B a d e < line G L B a d f :=
  sub_lt_sub_right (wt_strict a hd (Nat.add_lt_add_left h _)) _

lemma Layout.ord_lt (s : Layout G P L B) (a : ℝ) (hd : 0 < d)
    (r : Sym2 V → ℕ) (he : e ∈ L) (hf : f ∈ L) (h : L.idxOf e < L.idxOf f) :
    key G P L B a d r e < key G P L B a d r f := by
  have le : tick L B e ≤ tick L B f := place_mono B h.le
  have m : line G L B a d e ≤ line G L B a d f :=
    sub_le_sub (wt_strict a hd |>.monotone (Nat.add_le_add_left le _)) le_rfl
  rw [key_lt]
  simp only [priority,serial,ite_eq_right (s.nt he),ite_eq_right (s.nt hf)]
  exact m.lt_or_eq.imp_right fun eq => ⟨eq,Nat.add_lt_add_left h _⟩

def Safe (L : List (Sym2 V)) (B : Finset (Sym2 V)) (r : Sym2 V → ℕ) :=
  ∀ e ∈ L, e ∉ B → tick L B e ≤ r e + 1

lemma Layout.safe (s : Layout G P L B) (a : ℝ) (hd : 0 < d) (r : Sym2 V → ℕ) :
    Safe L B (orderLow G P L B a d r) := by
  intro e he _
  let l := L.take (L.idxOf e)
  have sub : (l.toFinset.filter fun f => f ∉ B) ⊆
      (low G B).filter fun f => key G P L B a d r f < key G P L B a d r e := by
    intro f hf
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hf
    have h' := List.mem_toFinset.mp hm
    have mf := List.mem_of_mem_take h'
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨s.graph (List.mem_toFinset.mpr mf),hn⟩,
      s.ord_lt a hd r mf he ((List.mem_take_iff_idxOf_lt mf).mp h')⟩
  have bound : (l.toFinset.filter fun f => f ∉ B).card ≤ orderLow G P L B a d r e :=
    Finset.card_le_card sub
  have nd : l.Nodup := s.nd.sublist (List.take_sublist _ _)
  have card := Finset.card_filter_add_card_filter_not (s := l.toFinset) (fun f => f ∈ B)
  rw [← count_card B nd, List.toFinset_card_of_nodup nd,
    show l.length = L.idxOf e from List.length_take_of_le (List.idxOf_le_length)] at card
  have bal : 2 * cnt B l ≤ L.idxOf e + 1 := s.bal _
  rw [s.tick_eq]
  change cnt B l ≤ _
  omega

-- A reserved edge depending on a low edge of level i is strictly
-- above the line for i. Therefore each pass fixes one more level.
lemma Layout.rise (s : Layout G P L B) (ha : 0 < a) (hd : 0 < d)
    (safe : Safe L B r) (he : e ∈ P) (hf : f ∈ rest G e) (hn : f ∉ B) :
    line G L B a d f < priority G P L B a d r e := by
  obtain ⟨x,hx,ix⟩ := (s.res.owns he).exists
  obtain ⟨g,hg,ig⟩ := s.big_at hx
  have ng : g ≠ e := by
    intro eq
    exact (s.nt (List.mem_toFinset.mp (s.bs hg))) (eq.symm ▸ he)
  have ne : f ≠ g := fun h => hn (h.symm ▸ hg)
  have gr : g ∈ rest G e := by
    rw [s.res.rest_eq he hx ix]
    exact Finset.mem_erase.mpr ⟨ng,inc.mpr ⟨s.big hg,ig⟩⟩
  have sub : ({f,g} : Finset (Sym2 V)) ⊆ rest G e :=
    Finset.insert_subset hf (Finset.singleton_subset_iff.mpr gr)
  have mf : f ∈ L := List.mem_toFinset.mp (s.all.symm ▸ s.res.rest_sub he hf)
  have le := safe f mf hn
  rw [priority, ite_eq_left he]
  apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => (wt_pos ha hd (label G L B r i)).le))
  rw [Finset.sum_pair ne]
  simp only [label, ite_eq_right hn, ite_eq_left hg,line,wt,Nat.cast_add]
  have hl := mul_le_mul_of_nonneg_right
    (show (tick L B f : ℝ) ≤ (r f : ℝ) + 1 by exact_mod_cast le) hd.le
  have hg' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (tick L B g)) hd.le
  linarith

def Agree (L : List (Sym2 V)) (B : Finset (Sym2 V)) (i : ℕ) (r r' : Sym2 V → ℕ) :=
  ∀ e ∈ L, e ∉ B → tick L B e < i → r e = r' e

lemma Layout.before (s : Layout G P L B) (ha : 0 < a) (hd : 0 < d)
    (safe : Safe L B r) {i : ℕ} (agree : Agree L B i r r')
    (he : e ∈ L) (lev : tick L B e ≤ i)
    (lt : key G P L B a d r f < key G P L B a d r e) :
    key G P L B a d r' f < key G P L B a d r' e := by
  have st : priority G P L B a d r f = priority G P L B a d r' f := by
    by_cases hp : f ∈ P
    · have le : priority G P L B a d r f ≤ line G L B a d e := by
        rw [key_lt] at lt
        have m := lt.imp_right And.left
        simp only [priority,ite_eq_right (s.nt he)] at m
        exact le_of_lt_or_eq m
      rw [priority,priority,ite_eq_left hp,ite_eq_left hp]
      apply Finset.sum_congr rfl
      intro g hg
      by_cases hb : g ∈ B
      · simp [label,hb]
      have ml : g ∈ L := List.mem_toFinset.mp (s.all.symm ▸ s.res.rest_sub hp hg)
      have t : tick L B g < i := by
        have h := (s.rise ha hd safe hp hg hb).trans_le le
        by_contra! q
        exact h.not_ge (sub_le_sub ((wt_strict a hd).monotone
          (Nat.add_le_add_left (lev.trans q) _)) le_rfl)
      simp [label,hb,agree g ml hb t]
    · simp [priority,hp]
  have se : priority G P L B a d r e = priority G P L B a d r' e := by
    simp [priority,s.nt he]
  rw [key_lt,← st,← se,← key_lt]
  exact lt

lemma Layout.pass (s : Layout G P L B) (ha : 0 < a) (hd : 0 < d)
    (safe : Safe L B r) (safe' : Safe L B r') {i : ℕ} (h : Agree L B i r r') :
    Agree L B (i+1) (orderLow G P L B a d r) (orderLow G P L B a d r') := by
  intro e he _ le
  unfold orderLow place
  congr 1
  ext f
  rw [Finset.mem_filter,Finset.mem_filter]
  have sym : Agree L B i r' r := fun g m b l => (h g m b l).symm
  exact and_congr_right fun _ => ⟨s.before ha hd safe h he (by omega),
    s.before ha hd safe' sym he (by omega)⟩

lemma Layout.stable (s : Layout G P L B) (ha : 0 < a) (hd : 0 < d) :
    ∃ r, r = orderLow G P L B a d r := by
  let F := orderLow G P L B a d
  have loop (i : ℕ) : ∃ r, Safe L B r ∧ Agree L B i r (F r) := by
    induction i with
    | zero =>
      refine ⟨F (fun _ => 0),s.safe a hd _,?_⟩
      intro e _ _ t
      omega
    | succ i ih =>
      obtain ⟨r,hs,h⟩ := ih
      exact ⟨F r,s.safe a hd _,s.pass ha hd hs (s.safe a hd r) h⟩
  obtain ⟨r,_,h⟩ := loop (B.card + 1)
  refine ⟨F r,?_⟩
  have eq : priority G P L B a d r = priority G P L B a d (F r) := by
    funext e
    by_cases hp : e ∈ P
    · rw [priority,priority,ite_eq_left hp,ite_eq_left hp]
      apply Finset.sum_congr rfl
      intro g hg
      have ml : g ∈ L := List.mem_toFinset.mp (s.all.symm ▸ s.res.rest_sub hp hg)
      by_cases hb : g ∈ B
      · simp [label,hb]
      have t : tick L B g < B.card + 1 := Nat.lt_succ_of_le (Finset.card_filter_le _ _)
      simp only [label,ite_eq_right hb,h g ml hb t]
    · simp [priority,hp]
  change orderLow G P L B a d r = orderLow G P L B a d (F r)
  have ke : key G P L B a d r = key G P L B a d (F r) := by
    funext e
    unfold key
    rw [eq]
  exact congrArg (place (low G B)) ke

lemma pos_degree (conn : G.Connected) (size : 3 ≤ Fintype.card V) (x : V) :
    0 < G.degree x := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact conn.preconnected.degree_pos_of_nontrivial x

lemma edge_pos (conn : G.Connected) (size : 3 ≤ Fintype.card V) :
    0 < G.edgeFinset.card := by
  obtain ⟨x⟩ := conn.nonempty
  exact lt_of_lt_of_le (by rw [G.card_incidenceFinset_eq_degree]; exact pos_degree conn size x)
    (Finset.card_le_card (G.incidenceFinset_subset x))

lemma bij_of_range {g : Sym2 V → ℕ} (pos : 0 < G.edgeFinset.card)
    (bound : ∀ e ∈ G.edgeFinset, g e < G.edgeFinset.card)
    (inj : ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, g e = g f → e = f) :
    Set.BijOn g G.edgeSet (Set.Icc 0 (G.edgeFinset.card - 1)) := by
  have hi : Set.InjOn g (G.edgeFinset : Set (Sym2 V)) := fun _ he _ hf => inj _ he _ hf
  have eq : G.edgeFinset.image g = Finset.range G.edgeFinset.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (bound e he)
    · rw [Finset.card_range, Finset.card_image_of_injOn hi]
  refine ⟨?_,fun e he f hf => inj _ (mem_edgeFinset.mpr he) _ (mem_edgeFinset.mpr hf),?_⟩
  · intro e he
    have := bound e (mem_edgeFinset.mpr he)
    exact ⟨Nat.zero_le _,by omega⟩
  · intro n hn
    obtain ⟨_,hn⟩ := Set.mem_Icc.mp hn
    have hm : n ∈ G.edgeFinset.image g := eq.symm ▸ Finset.mem_range.mpr (by omega)
    obtain ⟨e,he,h⟩ := Finset.mem_image.mp hm
    exact ⟨e,mem_edgeFinset.mp he,h⟩

structure Ranked (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) (a d : ℝ) (r : Sym2 V → ℕ) : Prop
    extends Layout G P L B where
  ha : 0 < a
  hd : 0 < d
  fixed : ∀ e, r e = orderLow G P L B a d r e

lemma Ranked.low_bound (s : Ranked G P L B a d r) (he : e ∈ low G B) :
    label G L B r e < (low G B).card := by
  rw [label,ite_eq_right (Finset.mem_sdiff.mp he).2,s.fixed e]
  exact place_bound _ he

lemma Ranked.before_lt (s : Ranked G P L B a d r) (he : e ∈ low G B) (hf : f ∈ low G B)
    (lt : key G P L B a d r e < key G P L B a d r f) :
    label G L B r e < label G L B r f := by
  simp only [label,ite_eq_right (Finset.mem_sdiff.mp he).2,ite_eq_right (Finset.mem_sdiff.mp hf).2]
  exact (s.fixed e).trans_lt ((place_lt he lt).trans_eq (s.fixed f).symm)

lemma Ranked.inject (s : Ranked G P L B a d r) (he : e ∈ G.edgeFinset)
    (hf : f ∈ G.edgeFinset) (eq : label G L B r e = label G L B r f) : e = f := by
  by_cases be : e ∈ B <;> by_cases bf : f ∈ B
  · simp only [label,ite_eq_left be,ite_eq_left bf,Nat.add_left_cancel_iff] at eq
    exact (List.idxOf_inj (List.mem_toFinset.mp (s.bs be))).mp (place_inj be bf eq)
  · have h := s.low_bound (e := f) (Finset.mem_sdiff.mpr ⟨hf,bf⟩)
    rw [← eq,label,ite_eq_left be] at h
    omega
  · have h := s.low_bound (e := e) (Finset.mem_sdiff.mpr ⟨he,be⟩)
    rw [eq,label,ite_eq_left bf] at h
    omega
  · simp only [label,ite_eq_right be,ite_eq_right bf] at eq
    exact s.key_inj he hf (place_inj (show e ∈ low G B from Finset.mem_sdiff.mpr ⟨he,be⟩)
      (Finset.mem_sdiff.mpr ⟨hf,bf⟩) ((s.fixed e).symm.trans (eq.trans (s.fixed f))))

lemma Ranked.bij (s : Ranked G P L B a d r) (pos : 0 < G.edgeFinset.card) :
    Set.BijOn (label G L B r) G.edgeSet (Set.Icc 0 (G.edgeFinset.card - 1)) := by
  apply bij_of_range pos _ (fun _ he _ hf => s.inject he hf)
  intro e he
  have h : (low G B).card + B.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card s.big
  by_cases be : e ∈ B
  · rw [label,ite_eq_left be,← h]
    exact Nat.add_lt_add_left (place_bound _ be) _
  · exact (s.low_bound (e := e) (Finset.mem_sdiff.mpr ⟨he,be⟩)).trans_le (by omega)

def total (G : SimpleGraph V) [DecidableRel G.Adj] (L : List (Sym2 V))
    (B : Finset (Sym2 V)) (a d : ℝ) (r : Sym2 V → ℕ) (x : V) :=
  ∑ e ∈ G.incidenceFinset x, wt a d (label G L B r e)

-- Each non-leaf sum has a distinguished low edge. Its complementary
-- term is in the closed interval from its priority to priority plus d.
-- At the upper endpoint, any subsequent low edge has strictly higher priority.
structure Ticket (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 V))
    (L : List (Sym2 V)) (B : Finset (Sym2 V)) (a d : ℝ) (r : Sym2 V → ℕ)
    (x : V) (e : Sym2 V) (t : ℝ) : Prop where
  small : e ∈ low G B
  hit : x ∈ e
  sum : total G L B a d r x = wt a d (label G L B r e) + t
  lo : priority G P L B a d r e ≤ t
  hi : t ≤ priority G P L B a d r e + d
  top : t = priority G P L B a d r e + d →
    ∀ g ∈ low G B, key G P L B a d r e < key G P L B a d r g →
      priority G P L B a d r e < priority G P L B a d r g
  tag : (e ∈ P ∧ 3 ≤ G.degree x) ∨
    (e ∉ P ∧ ∃ f ∈ B, x ∈ f ∧ t = wt a d (label G L B r f))

lemma Ranked.ticket_hub (s : Ranked G P L B a d r) (h : 3 ≤ G.degree x) :
    ∃ e t, Ticket G P L B a d r x e t := by
  obtain ⟨e,he,hx⟩ := (s.res.one x h).exists
  refine ⟨e,priority G P L B a d r e,s.small he,hx,?_,le_rfl,le_add_of_nonneg_right s.hd.le,
    fun eq => (ne_of_lt (lt_add_of_pos_right _ s.hd) eq).elim,Or.inl ⟨he,h⟩⟩
  rw [priority,ite_eq_left he,s.res.rest_eq he h hx]
  exact (Finset.add_sum_erase (G.incidenceFinset x)
    (fun f => wt a d (label G L B r f)) (inc.mpr ⟨s.res.sub he,hx⟩)).symm

lemma Ranked.jump (s : Ranked G P L B a d r) (he : e ∈ L) (hf : f ∈ B)
    (adj : L.idxOf f = L.idxOf e + 1) (eq : tick L B f = tick L B e)
    {g : Sym2 V} (hg : g ∈ low G B) (lt : key G P L B a d r e < key G P L B a d r g) :
    priority G P L B a d r e < priority G P L B a d r g := by
  rcases key_lt.mp lt with h | ⟨_,hs⟩
  · exact h
  have hp : g ∉ P := fun h => (serial_before L h (s.nt he)).not_ge hs.le
  simp only [serial,ite_eq_right (s.nt he),ite_eq_right hp,Nat.add_lt_add_iff_left] at hs
  have ng : L.idxOf f ≠ L.idxOf g := by
    intro h
    have m := (List.idxOf_inj (List.mem_toFinset.mp (s.bs hf))).mp h
    exact (Finset.mem_sdiff.mp hg).2 (m ▸ hf)
  have gt : L.idxOf f < L.idxOf g := by omega
  have ht : tick L B f < tick L B g := place_lt hf gt
  rw [priority,priority,ite_eq_right (s.nt he),ite_eq_right hp]
  exact line_strict G a s.hd (eq ▸ ht)

lemma Ranked.ticket_two (s : Ranked G P L B a d r) (h : G.degree x = 2) :
    ∃ e t, Ticket G P L B a d r x e t := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp
    (show 0 < (G.incidenceFinset x).card by rw [G.card_incidenceFinset_eq_degree,h]; decide)
  obtain ⟨mg,ix⟩ := inc.mp hz
  have np : z ∉ P := fun hp => by have := s.res.ends hp ix; omega
  obtain ⟨l,e,f,j,hl,he,hf,alt⟩ := s.pair x h ⟨z,List.mem_toFinset.mpr (s.ord mg np),ix⟩
  obtain ⟨ne,ie,if'⟩ := pair_edges s.nd s.graph hl he hf
  have i : e ∈ L := by simp [hl]
  have j' : f ∈ L := by simp [hl]
  obtain ⟨adj,te⟩ := s.adjacent hl
  have sum : total G L B a d r x = wt a d (label G L B r e) + wt a d (label G L B r f) := by
    rw [total,two_inc h ie if' ne,Finset.sum_pair ne]
  by_cases be : e ∈ B
  · have bf := alt.mp be
    have t : wt a d (label G L B r e) = priority G P L B a d r f := by
      simp only [label,ite_eq_left be,priority,ite_eq_right (s.nt j'),line,te,wt,Nat.cast_add,Nat.cast_one]
      ring
    refine ⟨f,wt a d (label G L B r e),Finset.mem_sdiff.mpr ⟨(inc.mp if').1,bf⟩,hf,
      sum.trans (add_comm _ _),t.ge,?_,?_,Or.inr ⟨s.nt j',e,be,he,rfl⟩⟩
    · rw [t]
      exact le_add_of_nonneg_right s.hd.le
    · intro eq
      exact (ne_of_lt (lt_add_of_pos_right _ s.hd) (t.symm.trans eq)).elim
  · have bf : f ∈ B := by by_contra no; exact be (alt.mpr no)
    rw [ite_eq_right be, Nat.add_zero] at te
    have t : wt a d (label G L B r f) = priority G P L B a d r e + d := by
      simp [label,bf,priority,s.nt i,line,te]
    exact ⟨e,wt a d (label G L B r f),Finset.mem_sdiff.mpr ⟨(inc.mp ie).1,be⟩,he,sum,
      (le_add_of_nonneg_right s.hd.le).trans_eq t.symm,t.le,fun _ _ => s.jump i bf adj te,
      Or.inr ⟨s.nt i,f,bf,hf,rfl⟩⟩

variable {t t' : ℝ}

lemma Ranked.compare (s : Ranked G P L B a d r) (tx : Ticket G P L B a d r x e t)
    (ty : Ticket G P L B a d r y f t') (lt : key G P L B a d r e < key G P L B a d r f) :
    total G L B a d r x < total G L B a d r y := by
  have n := s.before_lt tx.small ty.small lt
  have lw : wt a d (label G L B r e) + d ≤ wt a d (label G L B r f) := by
    have h := (wt_strict a s.hd).monotone (Nat.succ_le_of_lt n)
    simpa only [wt,Nat.cast_succ,add_mul,one_mul,add_assoc] using h
  have st : t < priority G P L B a d r f + d := by
    rcases tx.hi.lt_or_eq with h|h
    · have m : priority G P L B a d r e ≤ priority G P L B a d r f :=
        le_of_lt_or_eq ((key_lt.mp lt).imp_right And.left)
      exact h.trans_le (add_le_add_left m _)
    · exact h.trans_lt (add_lt_add_left (tx.top h f ty.small lt) _)
  rw [tx.sum,ty.sum]
  linarith only [lw, st, ty.lo]

lemma Ranked.same (s : Ranked G P L B a d r) (tx : Ticket G P L B a d r x e t)
    (ty : Ticket G P L B a d r y e t')
    (h : total G L B a d r x = total G L B a d r y) : x = y := by
  rw [tx.sum,ty.sum] at h
  have ht := add_left_cancel h
  rcases tx.tag with ⟨he,hx⟩ | ⟨he,g,hg,ig,eq⟩
  · rcases ty.tag with ⟨_,hy⟩ | ⟨hn,_⟩
    · exact (s.res.owns he).unique ⟨hx,tx.hit⟩ ⟨hy,ty.hit⟩
    · contradiction
  · rcases ty.tag with ⟨hp,_⟩ | ⟨_,k,hk,ik,eq'⟩
    · contradiction
    have eg := s.inject (s.big hg) (s.big hk)
      ((wt_strict a s.hd).injective (eq.symm.trans (ht.trans eq')))
    subst k
    exact same_end tx.hit ig ty.hit ik (fun eq => (Finset.mem_sdiff.mp tx.small).2 (eq.symm ▸ hg))

lemma Ranked.inner (s : Ranked G P L B a d r) (dx : 2 ≤ G.degree x) (dy : 2 ≤ G.degree y)
    (h : total G L B a d r x = total G L B a d r y) : x = y := by
  have find : ∀ u, 2 ≤ G.degree u → ∃ e t, Ticket G P L B a d r u e t := by
    intro u du
    rcases du.eq_or_lt with eq | gt
    · exact s.ticket_two eq.symm
    · exact s.ticket_hub gt
  obtain ⟨e,t,tx⟩ := find x dx
  obtain ⟨f,t',ty⟩ := find y dy
  rcases lt_trichotomy (key G P L B a d r e) (key G P L B a d r f) with lt|eq|gt
  · exact ((s.compare tx ty lt).ne h).elim
  · have ef := s.key_inj (Finset.mem_sdiff.mp tx.small).1 (Finset.mem_sdiff.mp ty.small).1 eq
    subst f
    exact s.same tx ty h
  · exact ((s.compare ty tx gt).ne h.symm).elim

lemma Ranked.leaf_total (s : Ranked G P L B a d r) (h : G.degree x = 1) :
    ∃ e ∈ G.incidenceFinset x, total G L B a d r x = wt a d (label G L B r e) ∧
      total G L B a d r x ≤ wt a d (low G B).card := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp ((G.card_incidenceFinset_eq_degree x).trans h)
  have m : e ∈ G.incidenceFinset x := by simp [he]
  refine ⟨e,m,?_⟩
  rw [total,he,Finset.sum_singleton]
  refine ⟨rfl,(wt_strict a s.hd).monotone ?_⟩
  by_cases hb : e ∈ B
  · obtain ⟨l,hl⟩ := s.leaf x h e hb (inc.mp m).2
    rw [label,ite_eq_left hb,s.tick_eq,hl]
    simp [cnt]
  · exact (s.low_bound (Finset.mem_sdiff.mpr ⟨(inc.mp m).1,hb⟩)).le

lemma Ranked.above (s : Ranked G P L B a d r) (h : 2 ≤ G.degree x) :
    wt a d (low G B).card < total G L B a d r x := by
  have big : Touch B x := by
    rcases h.eq_or_lt with eq | gt
    · obtain ⟨e,t,tx⟩ := s.ticket_two eq.symm
      rcases tx.tag with ⟨_,hn⟩ | ⟨_,f,hf,if',_⟩
      · omega
      · exact ⟨f,hf,if'⟩
    · exact s.big_at gt
  obtain ⟨e,hb,hx⟩ := big
  have m : e ∈ G.incidenceFinset x := inc.mpr ⟨s.big hb,hx⟩
  have g : wt a d (low G B).card ≤ wt a d (label G L B r e) := by
    apply (wt_strict a s.hd).monotone
    rw [label,ite_eq_left hb]
    omega
  rw [total,← Finset.add_sum_erase _ _ m]
  apply g.trans_lt
  apply lt_add_of_pos_right
  apply Finset.sum_pos (fun _ _ => wt_pos s.ha s.hd _)
  rw [← Finset.card_pos,Finset.card_erase_of_mem m,G.card_incidenceFinset_eq_degree]
  omega

lemma Ranked.distinct (s : Ranked G P L B a d r) (conn : G.Connected)
    (size : 3 ≤ Fintype.card V) : Function.Injective (total G L B a d r) := by
  intro x y eq
  have dx := pos_degree conn size x
  have dy := pos_degree conn size y
  by_cases hx : G.degree x = 1
  · obtain ⟨e,he,ex,lx⟩ := s.leaf_total hx
    by_cases hy : G.degree y = 1
    · obtain ⟨f,hf,ey,_⟩ := s.leaf_total hy
      rw [ex,ey] at eq
      have ef := s.inject (inc.mp he).1 (inc.mp hf).1 ((wt_strict a s.hd).injective eq)
      subst f
      exact leaf_unique conn size hx hy he hf
    · exact ((s.above (x := y) (by omega)).not_ge (eq ▸ lx)).elim
  by_cases hy : G.degree y = 1
  · obtain ⟨_,_,_,ly⟩ := s.leaf_total hy
    exact ((s.above (x := x) (by omega)).not_ge (eq.symm ▸ ly)).elim
  exact s.inner (by omega) (by omega) eq

-- In a single cycle use even labels up, odd labels down.
def sweep (m i : ℕ) := if 2 * i < m then 2 * i else 2 * (m - i) - 1

lemma sweep_bound {m i : ℕ} (hi : i < m) : sweep m i < m := by
  unfold sweep
  split <;> omega

lemma sweep_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : sweep m i = sweep m j) : i = j := by
  unfold sweep at h
  split_ifs at h <;> omega

def Around (m i j : ℕ) := i < m ∧ j < m ∧ (j = i + 1 ∨ (i + 1 = m ∧ j = 0))

lemma sweep_sum {m i j k l : ℕ} (size : 3 ≤ m) (h : Around m i j) (q : Around m k l)
    (eq : sweep m i + sweep m j = sweep m k + sweep m l) : i = k ∧ j = l := by
  unfold Around at h q
  unfold sweep at eq
  split_ifs at eq <;> omega

lemma cycle_pair (h : Trip G.edgeFinset u L u) (n : L ≠ [])
    (done : ∀ e ∈ G.edgeFinset, u ∈ e → e ∈ L) (du : G.degree u = 2)
    (hx : Touch L.toFinset x) :
    ∃ e f, e ∈ G.incidenceFinset x ∧ f ∈ G.incidenceFinset x ∧ e ≠ f ∧
      Around L.length (L.idxOf e) (L.idxOf f) := by
  by_cases eq : x = u
  · subst x
    have us : G.incidenceFinset u ⊆ L.toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (done e (inc.mp he).1 (inc.mp he).2)
    have le := Finset.card_le_card us
    rw [G.card_incidenceFinset_eq_degree,du,List.toFinset_card_of_nodup h.nd] at le
    obtain ⟨y,l,hl,he,_⟩ := h.last n
    obtain ⟨f,k,hk,hf⟩ := h.first n
    have ef : s(y,u) ∈ G.incidenceFinset u := inc.mpr ⟨he,by simp⟩
    have gf : f ∈ G.incidenceFinset u := inc.mpr ⟨h.sub (by simp [hk]),hf⟩
    have ie := (split_info h.nd hl).1
    have m : l.length + 1 = L.length := by simp [hl]
    have j : L.idxOf f = 0 := by simp [hk]
    have ne : s(y,u) ≠ f := by
      intro e
      rw [e] at ie
      omega
    exact ⟨_,_,ef,gf,ne,by unfold Around; omega⟩
  obtain ⟨g,hg,ig⟩ := hx
  obtain ⟨l,e,f,k,hl,he,hf⟩ :=
    (h.locate eq (List.mem_toFinset.mp hg) ig).resolve_right (fun m => eq m.1)
  obtain ⟨ne,ie,if'⟩ := pair_edges h.nd h.sub hl he hf
  have i := (split_info h.nd hl).1
  have j := (split_info h.nd (show L = (l ++ [e]) ++ f :: k by simp [hl])).1
  have m : L.length = l.length + (k.length + 1 + 1) := by simp [hl]
  rw [List.length_append,List.length_singleton] at j
  exact ⟨_,_,ie,if',ne,by unfold Around; omega⟩

lemma cycle_data (conn : G.Connected) (all : ∀ v, G.degree v = 2) :
    ∃ L : List (Sym2 V), L.Nodup ∧ L.toFinset = G.edgeFinset ∧
    ∀ x, ∃ e f, e ∈ G.incidenceFinset x ∧ f ∈ G.incidenceFinset x ∧ e ≠ f ∧
      Around L.length (L.idxOf e) (L.idxOf f) := by
  obtain ⟨u⟩ := conn.nonempty
  obtain ⟨e,he⟩ := Finset.card_pos.mp
    (show 0 < (G.incidenceFinset u).card by rw [G.card_incidenceFinset_eq_degree,all]; decide)
  have hu : Touch G.edgeFinset u := ⟨e,inc.mp he⟩
  obtain ⟨v,L,h,n,done⟩ := max_trip hu
  have eq := cycle_closed h n done (all v)
  subst v
  have root : Touch L.toFinset u :=
    ⟨e,List.mem_toFinset.mpr (done e (inc.mp he).1 (inc.mp he).2),(inc.mp he).2⟩
  have both : ∀ x, Touch L.toFinset x → G.incidenceFinset x ⊆ L.toFinset := by
    intro x hx
    obtain ⟨e,f,ie,if',ne,adj⟩ := cycle_pair h n done (all u) hx
    rw [two_inc (all x) ie if' ne]
    exact Finset.insert_subset (List.mem_toFinset.mpr (List.idxOf_lt_length_iff.mp adj.1))
      (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (List.idxOf_lt_length_iff.mp adj.2.1)))
  have every : ∀ x, Touch L.toFinset x := by
    apply propagate conn root
    intro x y hx ha
    exact ⟨s(x,y),both x hx (mem_incidenceFinset.mpr ((G.mem_incidenceSet x y).mpr ha)),by simp⟩
  refine ⟨L,h.nd,Finset.Subset.antisymm h.sub ?_,fun x => cycle_pair h n done (all u) (every x)⟩
  intro g hg
  induction g using Sym2.inductionOn with
  | _ x y => exact both x (every x) (inc.mpr ⟨hg,by simp⟩)

def Answer (G : SimpleGraph V) [DecidableRel G.Adj] (a d : ℝ) :=
  ∃ g : Sym2 V → ℕ, Set.BijOn g G.edgeSet (Set.Icc 0 (G.edgeFinset.card - 1)) ∧
    Function.Injective (fun x : V => ∑ e ∈ G.incidenceFinset x, wt a d (g e))

lemma cycle_answer (conn : G.Connected) (size : 3 ≤ Fintype.card V)
    (all : ∀ v, G.degree v = 2) (a : ℝ) (hd : 0 < d) : Answer G a d := by
  obtain ⟨L,nd,eq,h⟩ := cycle_data conn all
  have len : L.length = G.edgeFinset.card := by rw [← eq,List.toFinset_card_of_nodup nd]
  have m : 3 ≤ L.length := by
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [all,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hs
    omega
  let g := fun e => sweep L.length (L.idxOf e)
  have mem : ∀ e ∈ G.edgeFinset, e ∈ L := fun _ he => List.mem_toFinset.mp (eq.symm ▸ he)
  have lt : ∀ e ∈ G.edgeFinset, L.idxOf e < L.length := fun e he =>
    List.idxOf_lt_length_of_mem (mem e he)
  refine ⟨g,bij_of_range (edge_pos conn size) ?_ ?_,?_⟩
  · intro e he
    exact (sweep_bound (lt e he)).trans_eq len
  · intro e he f hf hgf
    exact (List.idxOf_inj (mem e he)).mp (sweep_inj (lt e he) (lt f hf) hgf)
  intro x y hs
  obtain ⟨e,f,ie,fi,ne,ar⟩ := h x
  obtain ⟨z,w,iz,wi,nz,ar'⟩ := h y
  simp only [two_inc (all x) ie fi ne,two_inc (all y) iz wi nz,Finset.sum_pair ne,
    Finset.sum_pair nz,wt] at hs
  have q : g e + g f = g z + g w := by
    have eq' : ((g e : ℝ) + g f) * d = ((g z : ℝ) + g w) * d := by linarith
    exact_mod_cast (mul_right_cancel₀ hd.ne' eq')
  obtain ⟨hz,hw⟩ := sweep_sum m ar ar' q
  have ez := (List.idxOf_inj (mem e (inc.mp ie).1)).mp hz
  have fw := (List.idxOf_inj (mem f (inc.mp fi).1)).mp hw
  subst z
  subst w
  exact same_end (inc.mp ie).2 (inc.mp fi).2 (inc.mp iz).2 (inc.mp wi).2 ne

lemma solve (conn : G.Connected) (size : 3 ≤ Fintype.card V)
    (hs : ∀ x, 3 ≤ G.degree x → ∃ y, G.Adj x y ∧ G.degree y = 1)
    (ha : 0 < a) (hd : 0 < d) : Answer G a d := by
  obtain ⟨P,p⟩ := reserve_exists hs
  by_cases hc : Free G P ∨ ∃ x, 3 ≤ G.degree x
  · obtain ⟨L,B,sc,eq⟩ := full_scan p conn hc
    have t : Layout G P L B := ⟨sc,p,eq⟩
    obtain ⟨r,hr⟩ := t.stable ha hd
    have s : Ranked G P L B a d r := ⟨t,ha,hd,congrFun hr⟩
    exact ⟨label G L B r,s.bij (edge_pos conn size),s.distinct conn size⟩
  · apply cycle_answer conn size _ a hd
    intro x
    have lo := pos_degree conn size x
    have hi : ¬ 3 ≤ G.degree x := fun h => hc (Or.inr ⟨x,h⟩)
    by_contra hn
    have d1 : G.degree x = 1 := by omega
    obtain ⟨e,he⟩ := Finset.card_pos.mp ((G.card_incidenceFinset_eq_degree x).symm ▸ lo :
      0 < (G.incidenceFinset x).card)
    have np : e ∉ P := by
      intro ep
      obtain ⟨y,hy,_⟩ := (p.owns ep).exists
      exact hc (Or.inr ⟨y,hy⟩)
    exact hc (Or.inl ⟨x,d1,e,Finset.mem_sdiff.mpr ⟨(inc.mp he).1,np⟩,(inc.mp he).2⟩)

lemma shift (pos : 0 < G.edgeFinset.card) (h : Answer G 1 1) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) := by
  obtain ⟨g,⟨map,inj,surj⟩,tot⟩ := h
  refine ⟨fun e => 1 + g e,⟨?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨_,m⟩ := Set.mem_Icc.mp (map he)
    change 1 + g e ∈ Set.Icc 1 G.edgeFinset.card
    exact Set.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro e he f hf h
    exact inj he hf (Nat.add_left_cancel h)
  · intro n hn
    obtain ⟨lo,hi⟩ := Set.mem_Icc.mp hn
    obtain ⟨e,he,eq⟩ := surj (show n - 1 ∈ Set.Icc 0 (G.edgeFinset.card - 1) from
      Set.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)
    exact ⟨e,he,by dsimp; omega⟩
  intro x y eq
  apply tot
  simp only [wt,mul_one]
  exact_mod_cast eq

end
end TrailWeights

theorem Conjectures.AntimagicGraphs.DegThreeSupportArithmeticAntimagic : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsArithmeticAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ (a d : ℝ), 0 < a → 0 < d →
        ∃ f : Sym2 V → ℕ,
          Set.BijOn f G.edgeSet (Set.Icc 0 (G.edgeFinset.card - 1)) ∧
          Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, (a + (f e : ℝ) * d))
  let IsDegThreeLeafSupported : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ v : V, 3 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → IsDegThreeLeafSupported G → IsArithmeticAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → IsDegThreeLeafSupported G → IsAntimagic G)) := by
  dsimp only
  constructor
  · intro V _ _ G _ conn size hs a d ha hd
    exact TrailWeights.solve conn size hs ha hd
  · intro V _ _ G _ conn size hs
    exact TrailWeights.shift (TrailWeights.edge_pos conn size)
      (TrailWeights.solve conn size hs zero_lt_one zero_lt_one)

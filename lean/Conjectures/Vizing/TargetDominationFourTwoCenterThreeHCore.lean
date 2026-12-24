import Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore.Routing
import Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore.Partition

section
-- VzClique
/-!
Selection of the two classes in the Vizing two-centre argument.
We use Vz.stable_split, following Doublet's stabilization lemma
(aiXiv:2612.06628, Lemma 2.1) and Wu and Peng. A maximal clique
and its complement reduce all remaining obstructions to a triple.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Geo

variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : Bool → V}
  {C : Bool → Finset V} {R S T U : Finset V} {p q t x y : V}

def Ready (G : SimpleGraph V) (b : Bool → V) : Prop := ∃ C, Suitable G b C

def Choice (G : SimpleGraph V) : Prop :=
  ∃ b : Bool → V, Disjoint (Hood G (b false)) (Hood G (b true)) ∧
    MinD G (remnant G b) 2 ∧ Ready G b

def sides (R S : Finset V) : Bool → Finset V := fun i => if i then S else R

theorem complete_cover (a : Cov G S (Hood G (b false)))
    (d : Cov G S (Hood G (b true))) (r : Cov G S (remnant G b)) :
    Cov G S univ := by
  intro x _
  by_cases h : x ∈ Hood G (b false)
  · exact a x h
  by_cases k : x ∈ Hood G (b true)
  · exact d x k
  exact r x (mem_sdiff.mpr ⟨mem_univ _,fun z => (mem_union.mp z).elim h k⟩)

theorem too_few (large : MinD G univ 4)
    (a : Cov G S (Hood G (b false))) (d : Cov G S (Hood G (b true)))
    (f : S.card ≤ 2) (r : Cov G (insert x S) (remnant G b)) : False := by
  have h := large.le (complete_cover (S := insert x S)
    (fun w hw => (a w hw).mono (subset_insert ..))
    (fun w hw => (d w hw).mono (subset_insert ..)) r)
  have := card_insert_le x S
  omega

theorem weak_of_stable (large : MinD G univ 4) (s : Stable G (remnant G b) C) :
    Weak G b C := by
  refine ⟨s.sub,s.all,s.dis,s.miss,?_⟩
  intro i S a d h
  by_contra! small
  obtain ⟨x,hx⟩ := s.fit (!i)
  apply too_few (x := x) large a d (by omega)
  intro w hw
  obtain ⟨j,hj⟩ := s.all w hw
  by_cases k : j = i
  · exact (h w (k ▸ hj)).mono (subset_insert ..)
  have e : j = (!i) := by cases i <;> cases j <;> simp_all
  exact ⟨x,mem_insert_self ..,hx w (e ▸ hj)⟩

theorem obstruction (large : MinD G univ 4) (no : ¬ Ready G b)
    (s : Stable G (remnant G b) C) :
    ∃ (i : Bool) (p q v : V), C i = {p,q} ∧ ¬ Near G p q ∧
      Spans G v ((remnant G b).erase p) := by
  have f : ¬ Safe G b C := fun h => no ⟨C,weak_of_stable large s,.inr h⟩
  unfold Safe at f
  push Not at f
  obtain ⟨i,p,q,e,n,v,h⟩ := f
  exact ⟨i,p,q,v,e,n,h⟩

omit [Fintype V] in
theorem stable_pair (h : U ⊆ R) (l : ∃ a, Spans G a U)
    (r : ∃ a, Spans G a (R \ U))
    (m : ∀ v ∈ U, ¬ Spans G v (R \ U)) (n : ∀ v ∈ R \ U, ¬ Spans G v U) :
    Stable G R (sides U (R \ U)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i; cases i
    · exact h
    · exact sdiff_subset
  · intro x hx
    by_cases k : x ∈ U
    · exact ⟨false,k⟩
    · exact ⟨true,mem_sdiff.mpr ⟨hx,k⟩⟩
  · intro i
    have e : Disjoint U (R \ U) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    cases i
    · exact e
    · exact e.symm
  · intro i; cases i
    · exact l
    · exact r
  · intro i; cases i
    · exact m
    · exact n

def CliqueOn (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ u ∈ U, Spans G u U

omit [Fintype V] in
theorem maximal (G : SimpleGraph V) (hp : p ∈ R) :
    ∃ U ⊆ R, p ∈ U ∧ CliqueOn G U ∧ ∀ v ∈ R \ U, ¬ Spans G v U := by
  let a := R.powerset.filter fun S => p ∈ S ∧ CliqueOn G S
  have mem : ({p} : Finset V) ∈ a := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),mem_singleton_self _,?_⟩
    intro u hu v hv
    obtain rfl := mem_singleton.mp hu
    obtain rfl := mem_singleton.mp hv
    exact near_self
  obtain ⟨U,hu,best⟩ := a.exists_max_image Finset.card ⟨_,mem⟩
  obtain ⟨r,pu,c⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp r
  refine ⟨U,sub,pu,c,?_⟩
  intro v hv t
  obtain ⟨vr,vu⟩ := mem_sdiff.mp hv
  have j : insert v U ∈ a := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vr sub),mem_insert_of_mem pu,?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|s <;> rcases mem_insert.mp hy with rfl|k
    · exact near_self
    · exact t y k
    · exact (t x s).symm
    · exact c x s y k
  have l := best _ j
  rw [card_insert_of_notMem vu] at l
  omega

theorem isolated (large : MinD G univ 4) (no : ¬ Ready G b)
    (cost : MinD G (remnant G b) 2) :
    ∃ p ∈ remnant G b, (∀ w ∈ (remnant G b).erase p, ¬ Near G w p) ∧
      ∃ x, Spans G x ((remnant G b).erase p) := by
  let R := remnant G b
  obtain ⟨C,s⟩ := stable_split cost
  obtain ⟨i,p,q,v,eq,n,hv⟩ := obstruction large no s
  have pi : p ∈ C i := by rw [eq]; simp
  have qi : q ∈ C i := by rw [eq]; simp
  have qr := s.sub i qi
  obtain ⟨U,ur,pu,c,miss⟩ := maximal G (s.sub i pi)
  have away (u) (hu : u ∈ U) : ¬ Near G u q := by
    intro uq
    have ui : u ∈ C (!i) := by
      obtain ⟨j,hj⟩ := s.all u (ur hu)
      by_cases k : j=i
      · rw [k,eq] at hj
        rcases mem_insert.mp hj with rfl|h
        · exact (n uq).elim
        · obtain rfl := mem_singleton.mp h
          exact (n (c p pu _ hu)).elim
      have e : j = (!i) := by cases i <;> cases j <;> simp_all
      exact e ▸ hj
    apply s.miss (!i) u ui
    rw [Bool.not_not,eq]
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    exact ha.elim (fun e => e.symm ▸ c u hu p pu) (fun e => e.symm ▸ uq)
  have qv : q ∈ R \ U := mem_sdiff.mpr ⟨qr,fun h => away _ h near_self⟩
  have st : Stable G R (sides U (R \ U)) := stable_pair ur ⟨p,c p pu⟩
    ⟨v,fun u hu => hv u (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu).2 (e.symm ▸ pu),
      (mem_sdiff.mp hu).1⟩)⟩ (fun u hu e => away u hu (e q qv)) miss
  obtain ⟨j,a,d,t,eq',ad,ht⟩ := obstruction large no st
  cases j
  · change U = {a,d} at eq'
    exact (ad (c a (by rw [eq']; simp) d (by rw [eq']; simp))).elim
  change R \ U = {a,d} at eq'
  have iq (w) (hw : w ∈ R.erase q) : ¬ Near G w q := by
    obtain ⟨ne,wr⟩ := mem_erase.mp hw
    by_cases wu : w ∈ U
    · exact away w wu
    have k : w ∈ R \ U := mem_sdiff.mpr ⟨wr,wu⟩
    rw [eq'] at k
    have l := eq' ▸ qv
    have da : ¬ Near G d a := fun z => ad z.symm
    simp only [mem_insert,mem_singleton] at k l
    grind
  by_cases aq : a=q
  · subst a; exact ⟨q,qr,iq,t,ht⟩
  have ar : a ∈ R := (mem_sdiff.mp (show a ∈ R \ U by rw [eq'];simp)).1
  have rh : ∀ w ∈ R.erase q, w ∈ U ∨ w = a := by
    intro w hw
    obtain ⟨ne,wr⟩ := mem_erase.mp hw
    by_cases wu : w ∈ U
    · exact .inl wu
    have x : w ∈ R \ U := mem_sdiff.mpr ⟨wr,wu⟩
    rw [eq'] at x
    have y := eq' ▸ qv
    simp only [mem_insert,mem_singleton] at x y
    grind
  by_cases f : ∀ w ∈ R.erase a, ¬ Near G w a
  · exact ⟨a,ar,f,t,ht⟩
  push Not at f
  obtain ⟨w,hw,e⟩ := f
  have wq : w ≠ q := by
    rintro rfl
    exact iq a (mem_erase.mpr ⟨aq,ar⟩) e.symm
  have wu := (rh w (mem_erase.mpr ⟨wq,mem_of_mem_erase hw⟩)).resolve_right (mem_erase.mp hw).1
  refine ⟨q,qr,iq,w,?_⟩
  intro b hb
  rcases rh b hb with h|rfl
  · exact c w wu b h
  · exact e

end Vz.Geo
end
end

section
-- VzSwitch
/-!
If the weak coverage test fails at an independent triple, its two
witnesses form an internal dominating pair for a new remainder.
This removes any need for edge criticality.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Geo

variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : Bool → V}
  {C : Bool → Finset V} {R S T U : Finset V} {p q t x y : V}

def Triple (G : SimpleGraph V) (R : Finset V) (p q t : V) : Prop :=
  R = {p,q,t} ∧ ¬Near G p q ∧ ¬Near G p t ∧ ¬Near G q t

theorem triple (large : MinD G univ 4) (no : ¬ Ready G b)
    (cost : MinD G (remnant G b) 2) :
    ∃ p q t, Triple G (remnant G b) p q t := by
  let R := remnant G b
  obtain ⟨p,pr,iso,x,xx⟩ := isolated large no cost
  have r : R \ {p} = R.erase p := sdiff_singleton_eq_erase p R
  have st : Stable G R (sides {p} (R \ {p})) := by
    refine stable_pair (singleton_subset_iff.mpr pr) ⟨p,?_⟩ ⟨x,r.symm ▸ xx⟩ ?_ ?_
    · intro a ha; rw [mem_singleton.mp ha]; exact near_self
    · intro a ha f
      obtain rfl := mem_singleton.mp ha
      have co : Cov G {a} R := by
        intro z hz
        by_cases e : z=a
        · exact sees_self (mem_singleton.mpr e)
        exact ⟨a,mem_singleton_self _,f z (mem_sdiff.mpr ⟨hz,by simpa⟩)⟩
      have l := cost.le co
      simp at l
    · intro a ha f
      exact iso a (r ▸ ha) (f p (mem_singleton_self _))
  obtain ⟨i,q,t,v,h,qt,_⟩ := obstruction large no st
  cases i
  · change ({p} : Finset V) = {q,t} at h
    have a : q ∈ ({p} : Finset V) := by rw [h]; simp
    have k : t ∈ ({p} : Finset V) := by rw [h]; simp
    exact (qt (.inl ((mem_singleton.mp a).trans (mem_singleton.mp k).symm))).elim
  change R \ {p} = {q,t} at h
  rw [r] at h
  have iq := iso q (show q ∈ R.erase p by rw [h]; simp)
  have it := iso t (show t ∈ R.erase p by rw [h]; simp)
  exact ⟨p,q,t,(insert_erase pr).symm.trans (congrArg (insert p) h),
    fun e => iq e.symm,fun e => it e.symm,qt⟩

omit [Fintype V] in
theorem Triple.three (f : Triple G R p q t) : R.card = 3 := by
  have pq : p ≠ q := fun e => f.2.1 (.inl e)
  have pt : p ≠ t := fun e => f.2.2.1 (.inl e)
  have qt : q ≠ t := fun e => f.2.2.2 (.inl e)
  simp [f.1,pq,pt,qt]

omit [Fintype V] in
theorem Triple.ind (f : Triple G R p q t) {a d : V} (ha : a ∈ R)
    (hd : d ∈ R) (e : Near G a d) : a = d := by
  rw [f.1] at ha hd
  simp only [mem_insert,mem_singleton] at ha hd
  have := e.symm
  obtain ⟨_,_,_,_⟩ := f
  grind

omit [Fintype V] in
theorem Triple.rotate (f : Triple G R p q t) : Triple G R q t p :=
  ⟨f.1.trans (by ext; simp; tauto), f.2.2.2, fun h => f.2.1 h.symm,
    fun h => f.2.2.1 h.symm⟩

theorem remnant_bound (large : MinD G univ 4) (s : Cov G S (remnant G b)) :
    2 ≤ S.card := by
  let T := insert (b false) (insert (b true) S)
  have h : Cov G T univ := by
    refine complete_cover (b := b) ?_ ?_ ?_
    · intro a ha
      exact ⟨_,mem_insert_self ..,(mem_hood.mp ha).symm⟩
    · intro a ha
      exact ⟨_,mem_insert_of_mem (mem_insert_self ..),(mem_hood.mp ha).symm⟩
    · intro a ha; exact (s a ha).mono (by intro z hz; exact mem_insert_of_mem (mem_insert_of_mem hz))
  have lb := large.le h
  unfold T at lb
  have := card_insert_le (b false) (insert (b true) S)
  have := card_insert_le (b true) S
  omega

theorem internal (large : MinD G univ 4) (sep : Disjoint (Hood G (b false)) (Hood G (b true)))
    (s : Cov G S (remnant G b)) (sub : S ⊆ remnant G b) (k : S.card ≤ 2) :
    Choice G := by
  have cost : MinD G (remnant G b) 2 := by
    refine ⟨⟨S,k.antisymm (remnant_bound large s),s⟩,?_⟩
    rintro m ⟨T,rfl,co⟩
    exact remnant_bound large co
  refine ⟨b,sep,cost,?_⟩
  by_contra no
  obtain ⟨p,q,t,h⟩ := triple large no cost
  have rev : remnant G b ⊆ S := by
    intro a ha
    obtain ⟨v,hv,e⟩ := s a ha
    exact h.ind (sub hv) ha e ▸ hv
  have := (card_le_card rev).trans k
  rw [h.three] at this
  omega

theorem change_centres (large : MinD G univ 4) (f : Triple G (remnant G b) p q t)
    (k : S.card ≤ 2) (a : Cov G S (Hood G (b false))) (d : Cov G S (Hood G (b true)))
    (see : Sees G S t) : Choice G := by
  have miss (x) (hx : x ∈ S) : ¬Near G x p ∧ ¬Near G x q := by
    constructor
    · intro e
      apply too_few (x := q) large a d k
      intro z hz
      rw [f.1] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨x,mem_insert_of_mem hx,e⟩
      · exact sees_self (mem_insert_self ..)
      · exact see.mono (subset_insert ..)
    · intro e
      apply too_few (x := p) large a d k
      intro z hz
      rw [f.1] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact sees_self (mem_insert_self ..)
      · exact ⟨x,mem_insert_of_mem hx,e⟩
      · exact see.mono (subset_insert ..)
  let c : Bool → V := fun i => if i then q else p
  have sep : Disjoint (Hood G (c false)) (Hood G (c true)) := by
    refine disjoint_left.mpr ?_
    intro w wp wq
    apply too_few (x := w) large a d k
    intro z hz
    rw [f.1] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨w,mem_insert_self ..,mem_hood.mp wp⟩
    · exact ⟨w,mem_insert_self ..,mem_hood.mp wq⟩
    · exact see.mono (subset_insert ..)
  refine internal (S := S) large sep ?_ ?_ k
  · intro z hz
    by_cases h : z ∈ Hood G (b false)
    · exact a z h
    by_cases l : z ∈ Hood G (b true)
    · exact d z l
    have r : z ∈ remnant G b :=
      mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_union.mp e).elim h l⟩
    rw [f.1] at r
    simp only [mem_insert,mem_singleton] at r
    have g := (mem_sdiff.mp hz).2
    rcases r with rfl|rfl|rfl
    · exact (g (mem_union_left _ (mem_hood.mpr near_self))).elim
    · exact (g (mem_union_right _ (mem_hood.mpr near_self))).elim
    · exact see
  · intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_union.mp e).elim
      (fun h => (miss z hz).1 (mem_hood.mp h)) (fun h => (miss z hz).2 (mem_hood.mp h))⟩

end Vz.Geo
end
end

section
-- VzGeometry
/-!
All three splits of an independent triple are available unless changing
the two centres already works. If all three are obstructed, their block
indices give a proper two-colouring of the triangle.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Geo

variable {V : Type} [Fintype V] {G : SimpleGraph V} {b : Bool → V}
  {C : Bool → Finset V} {R S T U : Finset V} {p q t x y : V}

theorem triple_weak (large : MinD G univ 4) (no : ¬Choice G)
    (f : Triple G (remnant G b) p q t) :
    Weak G b (sides {p,q} {t}) := by
  obtain ⟨eq,pq,pt,qt⟩ := f
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i w hw
    rw [eq]
    cases i <;> simp only [sides,Bool.false_eq_true,ite_false,ite_true,mem_insert,mem_singleton]
      at hw ⊢ <;> tauto
  · intro w hw
    rw [eq] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨false,mem_insert_self ..⟩
    · exact ⟨false,mem_insert_of_mem (mem_singleton_self _)⟩
    · exact ⟨true,mem_singleton_self _⟩
  · have d : Disjoint ({p,q} : Finset V) {t} := by
      refine disjoint_left.mpr ?_
      intro w hw h
      obtain rfl := mem_singleton.mp h
      simp only [mem_insert,mem_singleton] at hw
      exact hw.elim (fun e => pt (.inl e.symm)) (fun e => qt (.inl e.symm))
    intro i; cases i
    · exact d
    · exact d.symm
  · intro i w hw h
    cases i
    · change w ∈ ({p,q} : Finset V) at hw
      have wt := h t (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact pt wt
      · exact qt wt
    · change w ∈ ({t} : Finset V) at hw
      obtain rfl := mem_singleton.mp hw
      exact pt (h p (mem_insert_self ..)).symm
  · intro i S a d h
    by_contra! small
    cases i
    · change Cov G S {p,q} at h
      apply too_few (x := t) large a d (by omega)
      intro w hw
      rw [eq] at hw
      have e : w ∈ insert t ({p,q} : Finset V) := by
        simp only [mem_insert,mem_singleton] at hw ⊢; tauto
      rcases mem_insert.mp e with rfl|r
      · exact sees_self (mem_insert_self ..)
      · exact (h w r).mono (subset_insert ..)
    · exact no (change_centres large ⟨eq,pq,pt,qt⟩ (by omega) a d (h t (mem_singleton_self _)))

def Arm (G : SimpleGraph V) (b : Bool → V) (i : Bool) (p t : V) : Prop :=
  ∃ a, Cov G {p,a} (Hood G (b i)) ∧ Sees G {p,a} t

theorem arms (large : MinD G univ 4) (no : ¬Choice G)
    (sep : Disjoint (Hood G (b false)) (Hood G (b true)))
    (cost : MinD G (remnant G b) 2) (f : Triple G (remnant G b) p q t) :
    ∃ i : Bool, Arm G b i p t ∧ Arm G b (!i) q t := by
  have e : Trouble G b (sides {p,q} {t}) := by
    by_contra bad
    exact no ⟨b,sep,cost,_,triple_weak large no f,.inl bad⟩
  obtain ⟨c,x,y,a,d,eq,n,_,_,ha,hd,at',dt⟩ := e
  cases c
  · change ({p,q} : Finset V) = {x,y} at eq
    change Cov G {x,a} {t} at at'
    change Cov G {y,d} {t} at dt
    have u : p ∈ ({x,y} : Finset V) := by rw [← eq]; simp
    have v : q ∈ ({x,y} : Finset V) := by rw [← eq]; simp
    have pq : p ≠ q := fun h => f.2.1 (.inl h)
    simp only [mem_insert,mem_singleton] at u v
    have pair : (x=p ∧ y=q) ∨ (x=q ∧ y=p) := by grind
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨false,⟨a,ha,at' t (mem_singleton_self _)⟩,d,hd,dt t (mem_singleton_self _)⟩
    · exact ⟨true,⟨d,hd,dt t (mem_singleton_self _)⟩,a,ha,at' t (mem_singleton_self _)⟩
  · change ({t} : Finset V) = {x,y} at eq
    have u : x ∈ ({t} : Finset V) := by rw [eq]; simp
    have v : y ∈ ({t} : Finset V) := by rw [eq]; simp
    exact (n (.inl ((mem_singleton.mp u).trans (mem_singleton.mp v).symm))).elim

theorem arm_fixed (large : MinD G univ 4) (f : Triple G (remnant G b) p q t)
    {i j : Bool} (hi : Arm G b i p t) (hj : Arm G b j p q) : i=j := by
  obtain ⟨a,ha,ht⟩ := hi
  obtain ⟨d,hd,hq⟩ := hj
  let S : Finset V := {p,a,d}
  have sa : ({p,a} : Finset V) ⊆ S := by
    intro w hw; simp only [S,mem_insert,mem_singleton] at hw ⊢; tauto
  have sd : ({p,d} : Finset V) ⊆ S := by
    intro w hw; simp only [S,mem_insert,mem_singleton] at hw ⊢; tauto
  have h : Cov G S (remnant G b) := by
    intro w hw
    rw [f.1] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact sees_self (mem_insert_self ..)
    · exact hq.mono sd
    · exact ht.mono sa
  have ca : Cov G S (Hood G (b i)) := fun w hw => (ha w hw).mono sa
  have cd : Cov G S (Hood G (b j)) := fun w hw => (hd w hw).mono sd
  have bd : S.card ≤ 3 := (card_insert_le p {a,d}).trans (Nat.add_le_add_right card_le_two 1)
  have imp (x : Cov G S (Hood G (b false))) (y : Cov G S (Hood G (b true))) :
      False := by
    have := large.le (complete_cover x y h)
    omega
  cases i <;> cases j
  · rfl
  · exact (imp ca cd).elim
  · exact (imp cd ca).elim
  · rfl

theorem choose (large : MinD G univ 4)
    (sep : Disjoint (Hood G (b false)) (Hood G (b true)))
    (cost : MinD G (remnant G b) 2) : Choice G := by
  by_contra no
  obtain ⟨p,q,t,f⟩ := triple large (fun h => no ⟨b,sep,cost,h⟩) cost
  obtain ⟨i,a,b'⟩ := arms large no sep cost f
  obtain ⟨j,c,d⟩ := arms large no sep cost f.rotate
  obtain ⟨k,e,g⟩ := arms large no sep cost f.rotate.rotate
  have x := arm_fixed large f a g
  have y := arm_fixed large f.rotate c b'
  have z := arm_fixed large f.rotate.rotate e d
  rw [y,Bool.not_not] at z
  rw [z] at x
  exact (Bool.not_eq_self _).mp x.symm

end Vz.Geo

namespace Vz

theorem geometry {V : Type} [Fintype V] (G : SimpleGraph V) (b : Bool → V)
    (large : MinD G univ 4)
    (sep : Disjoint (Hood G (b false)) (Hood G (b true)))
    (cost : MinD G (remnant G b) 2) :
    ∃ (b' : Bool → V) (C : Bool → Finset V),
      Disjoint (Hood G (b' false)) (Hood G (b' true)) ∧
      MinD G (remnant G b') 2 ∧ Suitable G b' C := by
  obtain ⟨b',s,d,C,h⟩ := Geo.choose large sep cost
  exact ⟨b',C,s,d,h⟩

end Vz
end
end

section
-- VzComplete
/-!
Combine the two block covers and the two color covers.
A remaining star edge is used in exactly one of the two disjoint
families K and E ∖ K, depending on whether both endpoints still need care.
-/
open Finset
open scoped Classical
noncomputable section

namespace Vz
variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
namespace Board
variable (F : Board G H)

variable [Fintype W]

theorem service {I T : Finset W} (g : F.Island I) (p : F.Pool I T) :
    ∃ X D Y : Palette W, Delivery H F.P T F.active X ∧
      (∀ i, Cov H (D i) (F.need I i)) ∧
      Palette.price X + Palette.price D + Palette.price Y ≤ Palette.price F.P + Palette.price (F.book I) ∧
      ∀ w ∈ F.openSet I, Palette.Has H (Palette.union X Y) w := by
  let s : ∀ i, StarCover H (F.book I i) (F.need I i) := fun i =>
    Classical.choice (stars (fun H => partition_full H) H _ _ (F.need_sub I i) (F.need_has I i))
  obtain ⟨P,S,E,hit,edge,pay⟩ := two_stars H (F.book I) (F.need I) s
  let L := (F.openSet I).filter fun w => w ∉ P ∧ w ∉ S
  let K := E.filter fun e => e.1 ∈ L ∧ e.2 ∈ L
  have ok : ∀ e ∈ K, H.Adj e.1 e.2 ∧ e.1 ∈ O H I ∧ e.2 ∈ O H I ∧
      e.1 ∉ F.spare I ∧ e.2 ∉ F.spare I ∧
      (∃ i, e.1 ∈ F.book I i ∧ e.2 ∈ F.book I i) ∧
      ∃ c, F.reads c e.1 ∧ F.reads c e.2 := by
    intro e he
    obtain ⟨ee,hl,hr⟩ := mem_filter.mp he
    obtain ⟨u,up,us⟩ := mem_filter.mp hl
    obtain ⟨v,vp,vs⟩ := mem_filter.mp hr
    obtain ⟨i,ei,ou,ov⟩ := edge e ee
    obtain ⟨hu,hv,a,only⟩ := (s i).edge e ei
    obtain ⟨oz,sz,_⟩ := mem_filter.mp u
    obtain ⟨ow,sw,_⟩ := mem_filter.mp v
    exact ⟨a,oz,ow,sz,sw,⟨i,F.need_sub I i hu,hv⟩, F.leaf_common g hu hv a only sz sw
      (fun h => (ou h).elim up us) (fun h => (ov h).elim vp vs)⟩
  obtain ⟨X,bx,del,xk⟩ := p.join K ok
  have alive := p.open_alive g del
  obtain ⟨D,Y,byd,cov,py,sy⟩ := pay X (F.openSet I) alive
  have one : ∀ e ∈ E \ K, e.1 ∉ L ∨ e.2 ∉ L := by
    intro e he
    obtain ⟨f,n⟩ := mem_sdiff.mp he
    by_cases k : e.1 ∈ L
    · exact .inr fun l => n (mem_filter.mpr ⟨f,k,l⟩)
    · exact .inl k
  obtain ⟨Z,bz,ez⟩ := settle_edges H X (E \ K) L one (fun w h => alive _ (mem_filter.mp h).1)
  refine ⟨X,D,Palette.union Y Z,del,cov,?_,?_⟩
  · have kc := card_sdiff_add_card_eq_card (show K ⊆ E from filter_subset _ _)
    have := Palette.price_union Y Z
    omega
  · intro w hw
    by_cases a : w ∈ P
    · exact (py _ a).left.right
    by_cases b : w ∈ S
    · exact fun c => (sy w hw b c).mono (union_subset_union Subset.rfl subset_union_left)
    obtain ⟨i,hi⟩ := (mem_filter.mp hw).2.2
    obtain ⟨e,ee,which⟩ := ((hit _ _ hi).resolve_left a).resolve_left b
    by_cases ek : e ∈ K
    · have k := xk _ ek
      rcases which with rfl|rfl
      · exact k.1.left
      · exact k.2.left
    · have z := ez e (mem_sdiff.mpr ⟨ee,ek⟩) w (mem_filter.mpr ⟨hw,a,b⟩) which
      exact fun c => (z c).mono (union_subset_union Subset.rfl subset_union_right)

theorem complete {h : ℕ} (hm : MinD H univ h) (geo : ¬ Trouble G F.b F.C ∨ Safe G F.b F.C) :
    4*h ≤ ∑ w, (F.X w).card := by
  obtain ⟨I,g⟩ := F.make_island
  obtain ⟨T,L,A,Z,p,s,c,iz,out,free⟩ := F.pick I
  obtain ⟨X,D,Y,del,cd,srv,co⟩ := F.service g p
  obtain ⟨R,br,cr⟩ := p.rest_paid g geo del s out (free X del)
  have both : ∀ w, Palette.Has H (Palette.union X (Palette.union Y R)) w := by
    intro w
    by_cases ow : w ∈ F.openSet I
    · exact fun j => (co w ow j).mono (union_subset_union Subset.rfl subset_union_left)
    · exact fun j => (cr w ow j).mono (union_subset_union Subset.rfl subset_union_right)
  have cb := Palette.two_cost hm both
  have b1 := Palette.price_union X (Palette.union Y R)
  have b2 := Palette.price_union Y R
  have color : 2*h ≤ Palette.price X + Palette.price Y + Palette.price R := by omega
  have bb : ∀ w, Palette.Has H (Palette.union (Palette.union (F.hold I) A) D) w :=
    fun w j => g.total j (c j) (cd j) w (mem_univ _)
  have ct := Palette.two_cost hm bb
  have a1 := Palette.price_union (Palette.union (F.hold I) A) D
  have a2 := Palette.price_union (F.hold I) A
  have blocks : 2*h ≤ Palette.price (F.hold I) + Palette.price A + Palette.price D := by omega
  have tot := g.price
  have pl := F.P_le
  rw [F.mass_eq]
  omega

end Board

theorem two_center [Fintype W] {h : ℕ} {D : Finset (V × W)} {x y : V}
    (large : MinD G univ 4) (base : MinD H univ h) (dom : Cov (G.boxProd H) D univ)
    (sep : Disjoint (Hood G x) (Hood G y))
    (rem : MinD G (univ \ (Hood G x ∪ Hood G y)) 2) :
    4*h ≤ D.card := by
  let b : Bool → V := fun i => if i then y else x
  have hr : MinD G (remnant G b) 2 := rem
  obtain ⟨b',C,hb,hc,weak,geo⟩ := geometry G b large
    (show Disjoint (Hood G (b false)) (Hood G (b true)) from sep) hr
  let F : Board G H := ⟨b',C,col D,large,hb,hc,weak,product_grid dom⟩
  rw [← sum_cols D]
  exact F.complete base geo

end Vz
end
end

theorem Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
      fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
        minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
    let hasFR : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∃ (a : ℕ) (w : Finset A → ℕ), 0 < a ∧ w ∅ = 0 ∧
        a * k ≤ ∑ T : Finset A, w T ∧
        ∀ X : Finset A,
          (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov K X T), w T) ≤ a * X.card
    let hasCluster : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∃ U : Finset A,
        (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, K.Adj a b → K.Adj b c → a ≠ c → K.Adj a c) ∧ minD K U k
    let hasQuot : SimpleGraph V → Prop :=
      fun K => ∃ (m : ℕ), m < Fintype.card V ∧
        ∃ (F : SimpleGraph (Fin m)) (f : V → Fin m),
          minD F Finset.univ 4 ∧ Function.Surjective f ∧
          ∀ X : Finset V, X.card < 4 → ∀ v : Fin m,
            (∀ x : V, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
            ∃ u ∈ X.image f, u = v ∨ F.Adj u v
    let extBadRem : V → Prop := fun z =>
      let Tz : Finset V := N G z
      let Uz : Finset V := Finset.univ \ Tz
      let Wz : Finset V := Finset.univ.filter (fun w => ¬ cov G Tz {w})
      let hard : Prop := ∀ S : Finset V, S ⊆ Uz → S.card ≤ 2 → ∃ w ∈ Wz, ¬ cov G S {w}
      let block3 : Prop :=
        ∃ (C : Fin 3 → Finset V) (a : Fin 3 → V),
          let hit := fun (S : Finset V) (i : Fin 3) => ∃ w ∈ S, w ∈ C i
          let ask := fun S : Finset V =>
            Finset.univ.filter (fun i : Fin 3 => hit S i ∨ cov G S (C i))
          (∀ i, a i ∈ C i ∧ C i ⊆ Wz) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
          (∀ u ∈ Uz, (ask {u}).card ≤ 1) ∧
          (∀ S : Finset V, S ⊆ Uz → S.card = 2 → 2 < (ask S).card →
            (∀ i j, hit S i → hit S j → i = j) ∧ ∀ i, a i ∉ S)
      let petersen : Prop :=
        ∃ f : V → Finset (Fin 5), (∀ w ∈ Wz, (f w).card = 2) ∧
          (∀ u ∈ Wz, ∀ w ∈ Wz, f u = f w → u = w) ∧
          (∀ s : Finset (Fin 5), s.card = 2 → ∃ w ∈ Wz, f w = s) ∧
          (∀ u ∈ Wz, ∀ w ∈ Wz, (G.Adj u w ↔ Disjoint (f u) (f w)))
      let rook : Prop :=
        ∃ e : Fin 4 × Fin 4 → V, Function.Injective e ∧ Finset.univ.image e = Wz ∧
          (∀ p q, ((e p = e q ∨ G.Adj (e p) (e q)) ↔ (p.1 = q.1 ∨ p.2 = q.2)))
      let cliqueTwins : Prop :=
        ∃ (A1 K1 : Finset V) (c d : V),
          A1.Nonempty ∧ K1.Nonempty ∧ Disjoint A1 K1 ∧ c ≠ d ∧
          c ∉ A1 ∪ K1 ∧ d ∉ A1 ∪ K1 ∧ A1 ∪ K1 ∪ {c, d} ⊆ Wz ∧
          (∀ u, (G.Adj c u ↔ u ∈ A1)) ∧ (∀ u, (G.Adj d u ↔ u ∈ A1)) ∧
          (∀ u ∈ K1, ∀ v ∈ K1, u ≠ v → G.Adj u v) ∧ minD G (A1 ∪ K1 ∪ {c, d}) 3
      (hard ∧ (block3 ∨ petersen ∨ rook)) ∨ cliqueTwins
    ∀ (h : ℕ) (D : Finset (V × W)) (x y : V),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ P : Finset V, pack G P → P.card ≤ 2) →
      (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
      let R : Finset V := Finset.univ \ (N G x ∪ N G y)
      minD G R 2 →
      (∀ r ∈ R, cov G (N G x) {r} ∨ cov G (N G y) {r}) →
      10 ≤ Fintype.card V → Fintype.card V ≠ 12 → Fintype.card V ≠ 13 →
      (∀ u : V, 4 ≤ (Finset.univ \ N G u).card) →
      ¬ hasFR G 4 → ¬ hasCluster G 4 → ¬ hasQuot G → (∀ z : V, ¬ extBadRem z) →
      H.Connected → crit H h → 4 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h → 2 * h + 1 ≤ Fintype.card W →
      3 * h ≤ D.card →
      4 * h ≤ D.card) := by
  intro V W _ _ _ _ G H cov minD N pack crit hasFR hasCluster hasQuot extBadRem
    h D x y hG hH dom _ _ _ sep R hr
  repeat' intro
  classical
  have he : R = Finset.univ \ (Vz.Hood G x ∪ Vz.Hood G y) := by
    ext v
    simp only [R,N,Vz.mem_hood,Vz.Near,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter,
      Finset.mem_univ,true_and]
  rw [he] at hr
  apply Vz.two_center (G:=G) (H:=H) (x:=x) (y:=y) (D:=D) (h:=h) hG hH dom _ hr
  exact Finset.disjoint_left.mpr fun z a b =>
    sep z ⟨(Vz.mem_hood.mp a).symm,(Vz.mem_hood.mp b).symm⟩

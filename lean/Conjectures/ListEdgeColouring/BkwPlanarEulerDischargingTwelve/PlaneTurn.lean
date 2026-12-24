import Mathlib
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneCount

/-!
Cyclic rotations, with repeated labels permitted. At every vertex the
entrance and exit of a proper nonempty set of slots are distinct.
-/

open Finset ThinGraph
namespace TwoDensity

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}

def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem prev_down {n : ℕ} (i : Fin n) (h : 0 < i.val) :
    (prev i).val = i.val - 1 := by
  change (i.val + n - 1) % n = _
  rw [show i.val + n - 1 = i.val - 1 + n by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem cyclic_close {n : ℕ} (P : Fin n → Prop) (step : ∀ i, P i → P (prev i))
    (a : Fin n) (ha : P a) (b : Fin n) : P b := by
  have down (i : Fin n) (hi : P i) (j : Fin n) (le : j.val ≤ i.val) : P j := by
    induction i using WellFounded.induction (measure (fun x : Fin n => x.val)).wf with
    | h i ih =>
      rcases le.eq_or_lt with eq | lt
      · exact (Fin.ext eq).symm ▸ hi
      have d := prev_down i (by omega)
      exact ih (prev i) (show (prev i).val < i.val by omega) (step i hi) (by omega)
  have hn := a.isLt
  let z : Fin n := ⟨0,by omega⟩
  have last : (prev z).val = n - 1 := by
    change (0 + n - 1) % n = _
    rw [zero_add,Nat.mod_eq_of_lt (by omega)]
  exact down _ (step z (down a ha z (Nat.zero_le _))) b (by omega)

theorem turn {n : ℕ} {C : Type} {f : Fin n → C} {c : C} {a b : Fin n}
    (ha : f a = c) (hb : f b ≠ c) :
    ∃ i j, i ≠ j ∧ f i = c ∧ f (prev i) ≠ c ∧ f j ≠ c ∧ f (prev j) = c := by
  have up : ∃ i, f i = c ∧ f (prev i) ≠ c := by
    by_contra! no
    exact hb (cyclic_close (fun i => f i = c) no a ha b)
  have dn : ∃ j, f j ≠ c ∧ f (prev j) = c := by
    by_contra! no
    exact cyclic_close (fun i => f i ≠ c) no b hb a ha
  obtain ⟨i,hi,pi⟩ := up
  obtain ⟨j,hj,pj⟩ := dn
  exact ⟨i,j,fun e => hj (e ▸ hi),hi,pi,hj,pj⟩

abbrev Slots [DecidableEq V] (D : E → Sym2 V) (S : Finset E) (C : Type) :=
  ∀ x, Fin (deg D S x) → C

variable [DecidableEq V] [DecidableEq E] {C : Type} {ρ : Slots D S E} {κ : Slots D S C}

structure Rotation (D : E → Sym2 V) (S : Finset E) (ρ : Slots D S E)
    (κ : Slots D S C) : Prop where
  cover : ∀ x ∈ live D S, univ.image (ρ x) = star D S x
  glue : ∀ e ∈ S, ∀ x y, x ≠ y → D e = s(x,y) →
    ∀ (i : Fin (deg D S x)) (j : Fin (deg D S y)), ρ x i = e → ρ y j = e →
      κ x i = κ y (prev j) ∧ κ x (prev i) = κ y j

def Flat (ρ : Slots D S E) (κ : Slots D S C) (T : Finset E) :=
  ∀ x ∈ live D S, ∀ i, ρ x i ∉ T → κ x i = κ x (prev i)

theorem Rotation.slot (r : Rotation D S ρ κ) (mx : x ∈ live D S)
    (i : Fin (deg D S x)) : ρ x i ∈ star D S x := by
  rw [← r.cover _ mx]
  exact mem_image_of_mem _ (mem_univ _)

theorem Rotation.find (r : Rotation D S ρ κ) (m : e ∈ star D S x) :
    ∃ i, ρ x i = e := by
  have mx := in_live.mpr ⟨e,in_star.mp m⟩
  rw [← r.cover _ mx] at m
  obtain ⟨i,_,eq⟩ := mem_image.mp m
  exact ⟨i,eq⟩

theorem Rotation.inj (r : Rotation D S ρ κ) (mx : x ∈ live D S) : Function.Injective (ρ x) := by
  have count : #(univ.image (ρ x)) = #(univ : Finset (Fin (deg D S x))) := by
    rw [r.cover _ mx,card_univ,Fintype.card_fin]
    rfl
  exact fun _ _ eq => card_image_iff.mp count (mem_univ _) (mem_univ _) eq

theorem Rotation.relabel (r : Rotation D S ρ κ) (f : C → C) :
    Rotation D S ρ (fun x i => f (κ x i)) := by
  refine ⟨r.cover,?_⟩
  intro e me x y ne eq i j a b
  obtain ⟨s,t⟩ := r.glue _ me _ _ ne eq i j a b
  exact ⟨congrArg f s,congrArg f t⟩

omit [DecidableEq E] in
theorem Flat.edge (h : Flat ρ κ T) (mx : x ∈ live D S) {i : Fin (deg D S x)}
    (d : κ x i ≠ κ x (prev i)) : ρ x i ∈ T :=
  Classical.byContradiction fun n => d (h _ mx _ n)

theorem Rotation.lone (r : Rotation D S ρ κ) (h : Flat ρ κ T) (mx : x ∈ live D S)
    (one : ∀ e ∈ star D T x, ∀ f ∈ star D T x, e = f)
    (i j : Fin (deg D S x)) : κ x i = κ x j := by
  by_contra ne
  obtain ⟨a,b,n,ha,pa,hb,pb⟩ := turn (f := κ x) (c := κ x j) (a := j) rfl ne
  have u (l) (d : κ x l ≠ κ x (prev l)) : ρ x l ∈ star D T x :=
    in_star.mpr ⟨h.edge mx d,(in_star.mp (r.slot mx l)).2⟩
  exact n (r.inj mx (one _ (u a (fun eq => pa (eq.symm.trans ha))) _
    (u b (fun eq => hb (eq.trans pb)))))

variable [DecidableEq C] {a : C}

def around (κ : Slots D S C) (x : V) := univ.image (κ x)
def colors (κ : Slots D S C) (T : Finset E) := (live D T).biUnion (around κ)

omit [DecidableEq E] in
theorem in_around : a ∈ around κ x ↔ ∃ i, κ x i = a := by
  simp only [around,mem_image,mem_univ,true_and]

omit [DecidableEq E] in
theorem in_colors : a ∈ colors κ T ↔ ∃ x ∈ live D T, a ∈ around κ x :=
  mem_biUnion

theorem Rotation.at_active (r : Rotation D S ρ κ) (su : T ⊆ S) (h : Flat ρ κ T)
    (mx : x ∈ live D T) (ma : a ∈ around κ x) :
    ∃ i, ρ x i ∈ T ∧ κ x i = a := by
  obtain ⟨j,hj⟩ := in_around.mp ma
  obtain ⟨e,me,ex⟩ := in_live.mp mx
  obtain ⟨i,hi⟩ := r.find (in_star.mpr ⟨su me,ex⟩)
  by_cases eq : κ x i = a
  · exact ⟨i,hi.symm ▸ me,eq⟩
  obtain ⟨l,_,_,hl,pl,_⟩ := turn hj eq
  exact ⟨l,h.edge (live_sub D su mx) (fun e => pl (e.symm.trans hl)),hl⟩

theorem Rotation.palette_le (r : Rotation D S ρ κ) (su : T ⊆ S) (h : Flat ρ κ T)
    (mx : x ∈ live D T) : #(around κ x) ≤ deg D T x := by
  let I : Finset (Fin (deg D S x)) := univ.filter fun i => ρ x i ∈ T
  have sub : around κ x ⊆ I.image (κ x) := by
    intro a ma
    obtain ⟨i,hi,eq⟩ := r.at_active su h mx ma
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  have old := live_sub D su mx
  exact card_le_card_of_injOn (ρ x)
    (fun i mi => in_star.mpr ⟨(mem_filter.mp mi).2,(in_star.mp (r.slot old i)).2⟩)
    (r.inj old).injOn

theorem Rotation.mirror (r : Rotation D S ρ κ) (lp : Loopless D)
    (he : Edge D S x y e) (i : Fin (deg D S x)) (eq : ρ x i = e)
    (site : κ x i = a ∨ κ x (prev i) = a) : a ∈ around κ y := by
  obtain ⟨j,hj⟩ := r.find he.flip.here
  obtain ⟨b,c⟩ := r.glue _ he.mem _ _ (lp.ne he) he.eq i j eq hj
  rw [in_around]
  rcases site with s | s
  · exact ⟨prev j,b.symm.trans s⟩
  exact ⟨j,c.symm.trans s⟩

/-- Two distinct slots at which a fixed color reaches an active edge. -/
theorem Rotation.exits (r : Rotation D S ρ κ) (su : T ⊆ S) (h : Flat ρ κ T)
    (mx : x ∈ live D T) (ma : a ∈ around κ x) (two : 2 ≤ deg D T x) :
    ∃ i j, ρ x i ≠ ρ x j ∧ ρ x i ∈ T ∧ ρ x j ∈ T ∧
      (κ x i = a ∨ κ x (prev i) = a) ∧ (κ x j = a ∨ κ x (prev j) = a) := by
  by_cases same : ∀ i, κ x i = a
  · obtain ⟨e,me,f,mf,ne⟩ := one_lt_card.mp two
    obtain ⟨i,eq⟩ := r.find (star_sub su D x me)
    obtain ⟨j,fq⟩ := r.find (star_sub su D x mf)
    refine ⟨i,j,?_,?_,?_,.inl (same i),.inl (same j)⟩
    · rwa [eq,fq]
    · rw [eq]; exact (in_star.mp me).1
    rw [fq]; exact (in_star.mp mf).1
  push Not at same
  obtain ⟨i,hi⟩ := in_around.mp ma
  obtain ⟨j,hj⟩ := same
  obtain ⟨b,c,ne,hb,pb,hc,pc⟩ := turn hi hj
  have old := live_sub D su mx
  exact ⟨b,c,(r.inj old).ne ne,h.edge old (fun e => pb (e.symm.trans hb)),
    h.edge old (fun e => hc (e.trans pc)),.inl hb,.inr pc⟩

end TwoDensity

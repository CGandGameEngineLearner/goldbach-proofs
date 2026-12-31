import Conjectures.TriangleLogSaving.Gc06.Scene
import Conjectures.TriangleLogSaving.Gc06.Mask

open Finset
open scoped BigOperators Classical
noncomputable section
namespace TileC

variable {k : ℕ} {v : V k}

private lemma asOrigin {a : ℤ} (ha : a ∈ insert v.a v.plain) : a ∈ v.origins := by
  rcases mem_insert.mp ha with rfl|hp
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_union_left _ hp)

private lemma jobOrigin (v : V k) (i : Job k) : v.t i ∈ v.origins :=
  mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v.t (mem_univ i)))

private lemma notJob (h : Dry v) {a : ℤ} (ha : a ∈ insert v.a v.plain)
    (i : Job k) : a ≠ v.t i := by
  have hi := mem_image_of_mem v.t (mem_univ i)
  rintro rfl'
  rw [← rfl'] at hi
  rcases mem_insert.mp ha with rfl|hp
  · exact h.far hi
  exact disjoint_left.mp h.out hp hi

private lemma offExtra (v : V k) {i : Job k} {x : ℤ} (hx : x ∈ offs v.s i) :
    x ∈ extra v.s :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)

private lemma zeroExtra (v : V k) : 0 ∈ extra v.s := mem_insert_self _ _

private lemma keyAdd {s : Ix k → ℤ} {S x y : ℤ} (hx : x ∈ extra s)
    (hy : y ∈ insert 0 (seed s ∪ rest s S)) : x+y ∈ keys s S :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hy,rfl⟩⟩

private lemma keyExtra (v : V k) {x : ℤ} (hx : x ∈ extra v.s) : x ∈ keys v.s v.S := by
  simpa only [add_zero] using keyAdd (S := v.S) hx (mem_insert_self 0 _)

private lemma auxElim {x : ℤ} (hx : x ∈ v.aux) :
    ∃ i, ∃ b ∈ offs v.s i, x = v.t i + b := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,e⟩ := mem_image.mp hi
  exact ⟨i,b,hb,e.symm⟩

private lemma leftElim {x : ℤ} (hx : x ∈ v.L) :
    x ∈ insert v.a v.plain ∨ ∃ i, ∃ b ∈ offs v.s i, x = v.t i + b := by
  rcases mem_insert.mp hx with rfl|hc
  · exact Or.inl (mem_insert_self _ _)
  rcases mem_union.mp hc with hp|ha
  · exact Or.inl (mem_insert_of_mem hp)
  exact Or.inr (auxElim ha)

private lemma baseLeft {x : ℤ} (hx : x ∈ insert v.a v.plain) : x ∈ v.L := by
  rcases mem_insert.mp hx with rfl|hp
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_union_left _ hp)

private lemma rightElim {x : ℤ} (hx : x ∈ v.R) : ∃ j : Fin k, x = v.t (.inl j) := by
  obtain ⟨j,_,e⟩ := mem_image.mp hx
  exact ⟨j,e.symm⟩

private lemma decompZ (v : V k) (x : ℤ) (hx : x ∈ v.Z) :
    ∃ a ∈ v.origins, ∃ b ∈ extra v.s, x = a+b := by
  rcases mem_union.mp hx with hl|hr
  · rcases leftElim hl with hp|⟨i,b,hb,e⟩
    · exact ⟨x,asOrigin hp,0,zeroExtra v,(add_zero _).symm⟩
    exact ⟨_,jobOrigin v i,b,offExtra v hb,e⟩
  obtain ⟨j,rfl⟩ := rightElim hr
  exact ⟨_,jobOrigin v (.inl j),0,zeroExtra v,(add_zero _).symm⟩

private lemma noAux (h : Dry v) {x : ℤ} (hx : x ∈ insert v.a v.plain) : x ∉ v.aux := by
  intro hu
  obtain ⟨i,b,hb,e⟩ := auxElim hu
  exact notJob h hx i (h.sep x (asOrigin hx) 0 (keyExtra v (zeroExtra v)) _
    (jobOrigin v i) b (keyExtra v (offExtra v hb)) (by rw [add_zero,e]))

private lemma noRight (h : Dry v) {x : ℤ} (hx : x ∈ insert v.a v.plain) : x ∉ v.R := by
  intro hr
  obtain ⟨j,e⟩ := rightElim hr
  exact notJob h hx _ e

theorem spatial {k : ℕ} {v : V k} (h : Dry v) :
   v.a ∉ v.C ∧ Disjoint v.L v.R ∧ v.plain ⊆ v.L ∧ v.a ∉ v.R ∧
   Disjoint v.plain (insert v.a (v.aux ∪ v.R)) ∧
   (∀ x ∈ v.Z, ∃ a ∈ v.origins, ∃ b ∈ extra v.s, x=a+b) ∧
   (∀ x ∈ v.Z, ∀ d ∈ allF v.s, ∀ y ∈ v.Z, ∀ b ∈ ports v.s v.S, x+d ≠ y+b) := by
  refine ⟨?_,disjoint_left.mpr ?_,fun _ hp => baseLeft (mem_insert_of_mem hp),
    noRight h (mem_insert_self _ _),disjoint_left.mpr ?_,decompZ v,?_⟩
  · exact fun hc => (mem_union.mp hc).elim h.no (noAux h (mem_insert_self _ _))
  · intro x hl hr
    rcases leftElim hl with hp|⟨i,b,hb,e⟩
    · exact noRight h hp hr
    obtain ⟨j,ej⟩ := rightElim hr
    have ij := h.inj (h.sep _ (jobOrigin v i) b (keyExtra v (offExtra v hb))
      _ (jobOrigin v (.inl j)) 0 (keyExtra v (zeroExtra v)) (by omega))
    subst i
    have eb : b = 0 := by omega
    subst b
    exact (mask h.hs j).1 hb
  · intro x hx hy
    rcases mem_insert.mp hy with rfl|ha
    · exact h.no hx
    exact (mem_union.mp ha).elim (noAux h (mem_insert_of_mem hx)) (noRight h (mem_insert_of_mem hx))
  intro x hx d hd y hy b hb eq
  obtain ⟨o,ho,p,hp,ex⟩ := decompZ v x hx
  obtain ⟨r,hr,q,hq,ey⟩ := decompZ v y hy
  have er := h.sep o ho (p+d)
    (keyAdd hp (mem_insert_of_mem (mem_union_right _ (mem_union_left _ hd)))) r hr
    (q+b) (keyAdd hq (mem_insert_of_mem (mem_union_right _ (mem_union_right _ hb)))) (by omega)
  have tp := h.tiny p (mem_union_left _ hp)
  have tq := h.tiny q (mem_union_left _ hq)
  have td := h.tiny d (mem_union_right _ (mem_union_right _ hd))
  have ts := h.big
  rcases mem_union.mp hb with hb|hb <;> obtain ⟨c,hc,ec⟩ := mem_image.mp hb <;>
    have tc := h.tiny c (mem_union_right _ (mem_union_left _ hc)) <;>
    simp only [abs_eq_max_neg] at tp tq td tc <;> omega

private lemma hitOrigin (h : Dry v) {u : ℤ → ℝ}
    (hu : ∀ x, u x ≠ 0 → x ∈ seed v.s ∪ allF v.s)
    {a d x : ℤ} (ha : a ∈ v.origins) (hd : d ∈ keys v.s v.S) (hx : u (a+d-x) ≠ 0)
    ⦃b : ℤ⦄ (hb : b ∈ v.origins) {e : ℤ} (he : e ∈ extra v.s) (eq : x = b+e) :
    a = b := by
  have mem : a+d-x ∈ seed v.s ∪ rest v.s v.S := by
    rcases mem_union.mp (hu _ hx) with hs|hf
    · exact mem_union_left _ hs
    exact mem_union_right _ (mem_union_left _ hf)
  exact h.sep a ha d hd b hb _ (keyAdd he (mem_insert_of_mem mem)) (by omega)

private lemma leftAtJob (h : Dry v) (u : ℤ → ℝ)
    (hu : ∀ x, u x ≠ 0 → x ∈ seed v.s ∪ allF v.s) (i : Job k)
    {d : ℤ} (hd : d ∈ keys v.s v.S) :
    (∑ x ∈ v.L, u (v.t i+d-x)) = ∑ e ∈ offs v.s i, u (d-e) := by
  let B := (offs v.s i).image fun e => v.t i+e
  have sub : B ⊆ v.L := fun _ hx =>
    mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
  calc
    _ = ∑ x ∈ B, u (v.t i+d-x) := by
      symm
      refine sum_subset sub ?_
      intro x hx hn
      by_contra hne
      have eq := hitOrigin h hu (jobOrigin v i) hd hne
      rcases leftElim hx with hp|⟨j,e,he,ex⟩
      · exact notJob h hp i (eq (asOrigin hp) (zeroExtra v) (add_zero _).symm).symm
      have ij := h.inj (eq (jobOrigin v j) (offExtra v he) ex)
      subst j
      exact hn (mem_image.mpr ⟨e,he,ex.symm⟩)
    _ = _ := by
      unfold B
      rw [sum_image (by intro x _ y _ he; exact add_left_cancel he)]
      exact sum_congr rfl fun x _ => congrArg u (by omega)

private lemma rightAtJob (h : Dry v) (u : ℤ → ℝ)
    (hu : ∀ x, u x ≠ 0 → x ∈ seed v.s ∪ allF v.s) (i : Job k)
    {d : ℤ} (hd : d ∈ keys v.s v.S) :
    (∑ x ∈ v.R, u (v.t i+d-x)) =
      ∑ e ∈ Sum.elim (fun _ => ({0} : Finset ℤ)) (fun _ => ∅) i, u (d-e) := by
  have unique (x : ℤ) (hx : x ∈ v.R) (hn : u (v.t i+d-x) ≠ 0) :
      ∃ j, i = Sum.inl j ∧ x = v.t (Sum.inl j) := by
    obtain ⟨j,ej⟩ := rightElim hx
    exact ⟨j,h.inj (hitOrigin h hu (jobOrigin v i) hd hn (jobOrigin v (.inl j))
      (zeroExtra v) (by rw [add_zero,ej])),ej⟩
  cases i with
  | inl i =>
    have hi : v.t (.inl i) ∈ v.R := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [sum_eq_single_of_mem _ hi]
    · simp
    intro x hx hn
    by_contra hne
    obtain ⟨j,ij,ex⟩ := unique x hx hne
    exact hn (ij.symm ▸ ex)
  | inr i =>
    rw [sum_eq_zero]
    · simp
    intro x hx
    by_contra hne
    obtain ⟨j,ij,_⟩ := unique x hx hne
    cases ij

theorem localize {k : ℕ} {v : V k} (h : Dry v) (u : ℤ → ℝ)
   (hu : ∀ x, u x ≠ 0 → x ∈ seed v.s ∪ allF v.s) :
   (∀ a ∈ insert v.a v.plain, ∀ d ∈ keys v.s v.S, sig v.L v.R u (a+d) = u d) ∧
   (∀ i : Job k, ∀ d ∈ keys v.s v.S, sig v.L v.R u (v.t i+d) =
     sig (offs v.s i) (Sum.elim (fun _ => ({0} : Finset ℤ)) (fun _ => ∅) i) u d) := by
  constructor
  · intro a ha d hd
    have ao := asOrigin ha
    have er : (∑ x ∈ v.R, u (a+d-x)) = 0 := by
      refine sum_eq_zero ?_
      intro x hx
      by_contra hne
      obtain ⟨j,rfl⟩ := rightElim hx
      exact notJob h ha _ (hitOrigin h hu ao hd hne (jobOrigin v (.inl j))
        (zeroExtra v) (add_zero _).symm)
    rw [sig,er,sub_zero,sum_eq_single_of_mem a (baseLeft ha),add_sub_cancel_left]
    intro x hx hn
    by_contra hne
    have eq := hitOrigin h hu ao hd hne
    rcases leftElim hx with hp|⟨i,e,he,ex⟩
    · exact hn (eq (asOrigin hp) (zeroExtra v) (add_zero _).symm).symm
    exact notJob h ha i (eq (jobOrigin v i) (offExtra v he) ex)
  intro i d hd
  exact congrArg₂ (· - ·) (leftAtJob h u hu i hd) (rightAtJob h u hu i hd)

end TileC

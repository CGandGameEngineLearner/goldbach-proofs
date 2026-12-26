import Conjectures.TriangleLogSaving.Ov01.Model
import Conjectures.TriangleLogSaving.Ov01.Exclude

namespace OV04
open PairErasure Finset OV01
open scoped Classical

def Same (w u : ℕ → ℝ) := ∀ U ∈ M, (obs U w)^2 = (obs U u)^2

def Equal (u v : ℕ → ℝ) := ∀ x ∈ D, u x = v x

noncomputable def variableSet (w : ℕ → ℝ) :=
  I.filter fun i => ∃ u, Pos u ∧ Same w u ∧ lin u i ≠ lin w i

noncomputable def dif (w u : ℕ → ℝ) : Finset ℕ :=
  I.filter fun i => lin w i ≠ lin u i

set_option maxRecDepth 8192 in
private theorem jointly {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    {u v : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (hs : Same u v)
    (di : lin u i ≠ lin v i) (dj : lin u j ≠ lin v j) : edge i j = true := by
  have both (k : ℕ) (hk : k ∈ I) (d : lin u k ≠ lin v k) :
      obs (row k) (fun x => u x + v x) = 0 := by
    have h := hs (row k) (mem_image_of_mem _ hk)
    rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left d]
    exact neg_add_cancel _
  exact edge_of_zero hi hj hne (fun x hx => add_pos (hu x hx) (hv x hx))
    (both i hi di) (both j hj dj)

/- If neither witness changes both rows with respect to the reference,
   the witnesses change both rows with respect to one another. -/
set_option maxRecDepth 8192 in
theorem clique {w : ℕ → ℝ} (hw : Pos w) :
    ∀ i ∈ variableSet w, ∀ j ∈ variableSet w, i ≠ j → edge i j = true := by
  intro i hi j hj ne
  obtain ⟨hI,u,hu,su,di⟩ := mem_filter.mp hi
  obtain ⟨hJ,v,hv,sv,dj⟩ := mem_filter.mp hj
  by_cases h : lin w j = lin u j
  · by_cases g : lin w i = lin v i
    · exact jointly hI hJ ne hu hv (fun U hU => (su U hU).symm.trans (sv U hU))
        (g ▸ di) (h ▸ dj.symm)
    exact jointly hI hJ ne hw hv sv g dj.symm
  exact jointly hI hJ ne hw hu su di.symm h

set_option maxRecDepth 8192 in
private theorem changes (X Y : ℕ → ℝ) (U : Finset ℕ) :
    U ∈ (dif X Y).image row ↔ U ∈ M ∧ obs U X ≠ obs U Y := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hi,d⟩ := mem_filter.mp hi
    exact ⟨mem_image_of_mem _ hi,d⟩
  · rintro ⟨h,d⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,d⟩,rfl⟩

set_option maxRecDepth 8192 in
theorem two_or_three {X Y : ℕ → ℝ} (px : Pos X) (py : Pos Y) (s : Same X Y)
    (hne : ¬ Equal X Y) : (dif X Y).card = 2 ∨ (dif X Y).card = 3 := by
  have h := bound px py hne s (changes X Y)
  have rank : Set.InjOn row (↑(dif X Y) : Set ℕ) :=
    fun _ hi _ hj => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  rw [card_image_iff.mpr rank] at h
  exact h

set_option maxRecDepth 8192 in
theorem pair_fam {X Y : ℕ → ℝ} (px : Pos X) (py : Pos Y) (s : Same X Y)
    (hne : ¬ Equal X Y) (n : (dif X Y).card = 2) : dif X Y ⊆ fam := by
  have ex : Exact ((dif X Y).image row) := ⟨X,Y,px,py,hne,s,changes X Y⟩
  have ordered (i j : ℕ) (lt : i < j) (eq : dif X Y = {i,j}) : dif X Y ⊆ fam := by
    have sub : ({i,j} : Finset ℕ) ⊆ I := eq ▸ (show dif X Y ⊆ I from filter_subset _ _)
    have hi := sub (mem_insert_self _ _)
    have hj := sub (mem_insert_of_mem (mem_singleton_self _))
    rw [eq,image_insert,image_singleton] at ex
    obtain ⟨fi,fj,_⟩ := mem2.mp (only2 hi hj lt ex)
    rw [eq,insert_subset_iff,singleton_subset_iff]
    exact ⟨fi,fj⟩
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp n
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ordered i j lt eq
  · exact ordered j i gt (eq.trans (pair_comm _ _))

end OV04

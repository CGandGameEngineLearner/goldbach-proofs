import Mathlib

/-!
Palette choices for a four-cycle, a pair of triangles and a triangle
with boundary colors prescribed. In the two-triangle argument only one
pair of lists needs to be tested for rigidity. We then defer the choice
of the edge next to that rigid pair until both central colors are known.
-/

open Finset
namespace ThinGraph.Palette

variable {A B P Q R T : Finset ℕ} {x y : ℕ}

theorem avoid (h : #T < #A) : ∃ x ∈ A, x ∉ T :=
  not_subset.mp fun sub => (not_lt_of_ge (card_le_card sub)) h

theorem one (ha : 2 ≤ #A) (x : ℕ) : ∃ y ∈ A, y ≠ x := by
  obtain ⟨y,hy,ne⟩ := avoid (A := A) (T := {x}) (by rw [card_singleton]; exact ha)
  exact ⟨y,hy,fun e => ne (mem_singleton.mpr e)⟩

theorem two (ha : 3 ≤ #A) (x y : ℕ) : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  obtain ⟨z,hz,ne⟩ := avoid (A := A) (T := {x,y}) (lt_of_le_of_lt card_le_two ha)
  simp only [mem_insert,mem_singleton,not_or] at ne
  exact ⟨z,hz,ne⟩

theorem three (ha : 4 ≤ #A) (x y z : ℕ) : ∃ t ∈ A, t ≠ x ∧ t ≠ y ∧ t ≠ z := by
  obtain ⟨t,ht,ne⟩ := avoid (A := A) (T := {x,y,z}) (lt_of_le_of_lt card_le_three ha)
  simp only [mem_insert,mem_singleton,not_or] at ne
  exact ⟨t,ht,ne⟩

theorem square (ha : 2 ≤ #A) (hb : 2 ≤ #B) (hp : 2 ≤ #P) (hq : 2 ≤ #Q) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ p ∈ P, ∃ q ∈ Q, x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
  by_cases xp : x ∈ P
  · by_cases xq : x ∈ Q
    · obtain ⟨a,ma,ax⟩ := one ha x
      obtain ⟨b,mb,bx⟩ := one hb x
      exact ⟨a,ma,b,mb,x,xp,x,xq,ax,ax,bx,bx⟩
    obtain ⟨p,mp,px⟩ := one hp x
    obtain ⟨y,my,yp⟩ := one hb p
    obtain ⟨q,mq,qy⟩ := one hq y
    exact ⟨x,hx,y,my,p,mp,q,mq,px.symm,(ne_of_mem_of_not_mem mq xq).symm,yp,qy.symm⟩
  obtain ⟨q,mq,qx⟩ := one hq x
  obtain ⟨y,my,yq⟩ := one hb q
  obtain ⟨p,mp,py⟩ := one hp y
  exact ⟨x,hx,y,my,p,mp,q,mq,(ne_of_mem_of_not_mem mp xp).symm,qx.symm,py.symm,yq⟩

def Bow (A B P Q R T : Finset ℕ) :=
  ∃ x ∈ A, ∃ y ∈ B, ∃ p ∈ P, ∃ q ∈ Q, ∃ r ∈ R, ∃ t ∈ T,
    x ≠ y ∧ x ≠ p ∧ x ≠ r ∧ x ≠ t ∧ y ≠ q ∧ y ≠ r ∧ y ≠ t ∧
    p ≠ r ∧ q ≠ t ∧ r ≠ t

theorem bow_free (hq : 2 ≤ #Q) (hr : 4 ≤ #R) (ht : 4 ≤ #T)
    (hx : x ∈ A) (hy : y ∈ B) (xy : x ≠ y)
    (free : ∀ r, r ≠ y → ∃ p ∈ P, p ≠ x ∧ p ≠ r) : Bow A B P Q R T := by
  obtain ⟨q,mq,qy⟩ := one hq y
  obtain ⟨t,mt,tx,ty,tq⟩ := three ht x y q
  obtain ⟨r,mr,rx,ry,rt⟩ := three hr x y t
  obtain ⟨p,mp,px,pr⟩ := free r ry
  exact ⟨x,hx,y,hy,p,mp,q,mq,r,mr,t,mt,xy,px.symm,rx.symm,tx.symm,qy.symm,
    ry.symm,ty.symm,pr,tq.symm,rt⟩

theorem bow (ha : 2 ≤ #A) (hb : 2 ≤ #B) (hp : 2 ≤ #P) (hq : 2 ≤ #Q)
    (hr : 4 ≤ #R) (ht : 4 ≤ #T) : Bow A B P Q R T := by
  by_cases cross : ∃ y ∈ B, y ∈ P
  · obtain ⟨y,my,py⟩ := cross
    obtain ⟨x,mx,xy⟩ := one ha y
    exact bow_free hq hr ht mx my xy (fun _ ry => ⟨y,py,xy.symm,ry.symm⟩)
  by_cases rigid : A ⊆ P
  · obtain ⟨y,my⟩ := card_pos.mp (show 0 < #B by omega)
    by_cases rich : 3 ≤ #P
    · obtain ⟨x,mx,xy⟩ := one ha y
      exact bow_free hq hr ht mx my xy (fun r _ => two rich x r)
    obtain ⟨r,mr,free⟩ := avoid (A := R) (T := insert y P)
      (by have := card_insert_le y P; omega)
    simp only [mem_insert,not_or] at free
    obtain ⟨q,mq,qy⟩ := one hq y
    obtain ⟨t,mt,ty,tq,tr⟩ := three ht y q r
    obtain ⟨x,mx,xt⟩ := one ha t
    obtain ⟨p,mp,px⟩ := one hp x
    exact ⟨x,mx,y,my,p,mp,q,mq,r,mr,t,mt,
      fun e => cross ⟨x,e.symm ▸ my,rigid mx⟩,px.symm,
      ne_of_mem_of_not_mem (rigid mx) free.2,xt,qy.symm,Ne.symm free.1,ty.symm,
      ne_of_mem_of_not_mem mp free.2,tq.symm,tr.symm⟩
  obtain ⟨x,mx,xp⟩ := not_subset.mp rigid
  obtain ⟨y,my,yx⟩ := one hb x
  refine bow_free hq hr ht mx my yx.symm ?_
  intro r _
  obtain ⟨p,mp,pr⟩ := one hp r
  exact ⟨p,mp,ne_of_mem_of_not_mem mp xp,pr⟩

def Triangle (A B P : Finset ℕ) (x y : ℕ) :=
  ∃ p ∈ A, ∃ q ∈ B, ∃ r ∈ P,
    p ≠ x ∧ q ≠ y ∧ r ≠ x ∧ r ≠ y ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r

theorem triangle_obstruction (ha : 3 ≤ #A) (hb : 3 ≤ #B) (hp : 3 ≤ #P)
    (bad : ¬ Triangle A B P x y) :
    ∃ U : Finset ℕ, x ∉ U ∧ y ∉ U ∧ A = insert x U ∧ B = insert y U := by
  obtain ⟨r,mr,rx,ry⟩ := two hp x y
  obtain ⟨p,mp,px,pr⟩ := two ha x r
  obtain ⟨q,mq,qy,qr⟩ := two hb y r
  have eq : p = q := by
    by_contra ne
    exact bad ⟨p,mp,q,mq,r,mr,px,qy,rx,ry,ne,pr,qr⟩
  subst q
  refine ⟨{p,r},by simp [Ne.symm px,Ne.symm rx],by simp [Ne.symm qy,Ne.symm ry],?_,?_⟩
  · apply eq_of_subset_of_card_le _ (card_le_three.trans ha)
    intro a ma
    simp only [mem_insert,mem_singleton]
    by_contra! ne
    exact bad ⟨a,ma,p,mq,r,mr,ne.1,qy,rx,ry,ne.2.1,ne.2.2,qr⟩
  apply eq_of_subset_of_card_le _ (card_le_three.trans hb)
  intro a ma
  simp only [mem_insert,mem_singleton]
  by_contra! ne
  exact bad ⟨p,mp,a,ma,r,mr,px,ne.1,rx,ry,Ne.symm ne.2.1,pr,ne.2.2⟩

/-- Either every unequal pair extends, or there is a single ordered
pair that must be avoided, even if equal boundary colors are allowed. -/
theorem triangle (ha : 3 ≤ #A) (hb : 3 ≤ #B) (hp : 3 ≤ #P) :
    (∀ x y, x ≠ y → Triangle A B P x y) ∨
    ∃ a b, ∀ x y, (x ≠ a ∨ y ≠ b) → Triangle A B P x y := by
  by_cases all : ∀ x y, x ≠ y → Triangle A B P x y
  · exact .inl all
  right
  push Not at all
  obtain ⟨a,b,ab,bad⟩ := all
  obtain ⟨U,au,bu,e,f⟩ := triangle_obstruction ha hb hp bad
  have aa : a ∈ A := e.symm ▸ mem_insert_self ..
  have bb : b ∈ B := f.symm ▸ mem_insert_self ..
  have na : a ∉ B := by rw [f]; simp [ab,au]
  have nb : b ∉ A := by rw [e]; simp [ab.symm,bu]
  refine ⟨a,b,fun x y h => ?_⟩
  by_contra no
  obtain ⟨T,_,_,g,j⟩ := triangle_obstruction ha hb hp no
  rcases h with ne | ne
  · rw [g] at aa
    rw [j] at na
    exact na (mem_insert_of_mem ((mem_insert.mp aa).resolve_left ne.symm))
  rw [j] at bb
  rw [g] at nb
  exact nb (mem_insert_of_mem ((mem_insert.mp bb).resolve_left ne.symm))

end ThinGraph.Palette

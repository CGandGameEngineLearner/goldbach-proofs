import Mathlib
import Conjectures.TriangleLogSaving.Ks03
import Conjectures.TriangleLogSaving.Nc01

namespace MenuChoice
open Finset ColumnBans
open ProjectionRows (six nine Twin First Second eye)
open SingletonCuts (Z)
open JRSeven (D)
open Extra (R live)
open OnePoint (read)
open scoped Classical
noncomputable section

def Good (w : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (live w).card
def Wins (S : Finset ℕ) :=
  ∀ e ∈ range 175, ∀ w v : ℕ → ℝ, Good w → Good v → LiftFrame.Agree e w v →
    (∀ x ∈ S, read {x} w = read {x} v) → ∀ i ∈ D, w i = v i
def Meets (S W : Finset ℕ) := ∃ x ∈ S, x ∈ W

lemma eligible {j x} (h : Avail j x) (hx : x ∈ D) : x ∈ Z := by
  obtain ⟨V,hV,eq⟩ := h
  refine mem_filter.mpr ⟨hx,singleton_subset_iff.mpr hx,singleton_nonempty _,?_,V,
    mem_powerset.mpr ((mem_powerset.mp hV).trans (erase_subset ..)),?_⟩
  · simp
  rw [image_singleton]
  exact eq

set_option maxRecDepth 8192 in
lemma eligible_pos {w : ℕ → ℝ} (p : ∀ x ∈ D, 0 < w x) : Good w := by
  refine ⟨fun x hx => (p x hx).le,?_⟩
  rw [live,filter_true_of_mem p,JRSeven.D,card_range]
  decide

set_option maxRecDepth 8192 in
lemma needed {S W g : Finset ℕ} {w v} (hs : S ⊆ Z) (win : Wins S)
    (tw : Twin g w v) (spec : Z.filter (fun x => eye x w ^ 2 ≠ eye x v ^ 2) = W) :
    Meets S W := by
  obtain ⟨pw,pv,ns,_,ag,_,_⟩ := tw
  by_contra fail
  apply ns
  apply win 85 (by decide) w v (eligible_pos pw) (eligible_pos pv)
  · intro i hi ne
    rw [OnePoint.read,OnePoint.read,Extra.readout,Extra.readout]
    exact ag i (mem_erase.mpr ⟨ne,hi⟩)
  intro x hx
  have mem := hs hx
  have inside : x ∈ D := (mem_filter.mp mem).1
  rw [OnePoint.read,OnePoint.read,ProjectionRows.read_single inside,ProjectionRows.read_single inside]
  exact of_not_not fun ne => fail ⟨x,hx,spec ▸ mem_filter.mpr ⟨mem,ne⟩⟩

set_option maxRecDepth 8192 in
lemma necessary {S : Finset ℕ} (hs : S ⊆ Z) (win : Wins S) :
    Meets S six ∧ Meets S nine := by
  obtain ⟨_,_,a⟩ := ProjectionRows.realize_six
  obtain ⟨_,_,b⟩ := ProjectionRows.realize_nine
  exact ⟨needed hs win a (ProjectionRows.spectrumA a),needed hs win b (ProjectionRows.spectrumB b)⟩

def Stock (T : Finset ℕ) := T ⊆ D ∧ ∀ j ∈ separate, ∃ S ∈ T.powerset, S.card ≤ 2 ∧
  (∀ x ∈ S, Avail j x) ∧ Wins S

set_option maxRecDepth 8192 in
lemma must {T} (h : Stock T) {j} (hj : j ∈ separate) :
    (∃ x ∈ T, x ∈ six ∧ Avail j x) ∧ (∃ y ∈ T, y ∈ nine ∧ Avail j y) := by
  obtain ⟨S,sub,_,avail,win⟩ := h.2 j hj
  have st := mem_powerset.mp sub
  have ss : S ⊆ Z := fun _ hx => eligible (avail _ hx) (h.1 (st hx))
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := necessary ss win
  exact ⟨⟨x,st hx,hx',avail x hx⟩,⟨y,st hy,hy',avail y hy⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma shortages :
    (∀ x ∈ six, x = 4 ∨ denied 141 x = true) ∧
    (∀ x ∈ six, x = 86 ∨ denied 110 x = true) ∧
    (∀ x ∈ nine, ∃ j ∈ separate, denied j x = true) ∧
    (∀ x ∈ nine, x ≠ 4 ∧ x ≠ 86) := by decide +kernel

set_option maxRecDepth 8192 in
theorem minimal {T} (h : Stock T) : 4 ≤ T.card := by
  obtain ⟨a,b,c,f⟩ := shortages
  obtain ⟨⟨x,hx,tx,ax⟩,y,hy,ty,_⟩ := must h (by decide : 141 ∈ separate)
  obtain ⟨z,hz,tz,az⟩ := (must h (by decide : 110 ∈ separate)).1
  have e : x = 4 := (a x tx).resolve_right fun u => denied_ok u ax
  have e' : z = 86 := (b z tz).resolve_right fun u => denied_ok u az
  subst x z
  obtain ⟨j,hj,no⟩ := c y ty
  obtain ⟨r,hr,tr,ar⟩ := (must h hj).2
  have ne : y ≠ r := fun e => denied_ok no (e.symm ▸ ar)
  have sub : ({4,86,y,r} : Finset ℕ) ⊆ T := by
    simp only [insert_subset_iff,singleton_subset_iff];exact ⟨hx,hz,hy,hr⟩
  have eq : ({4,86,y,r} : Finset ℕ).card = 4 := by
    obtain ⟨ay,by'⟩ := f y ty
    obtain ⟨ar',br⟩ := f r tr
    simp [ne,ay.symm,by'.symm,ar'.symm,br.symm]
  exact eq ▸ card_le_card sub

def reserve : Finset ℕ := {4,86,10,155}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem choices : reserve ⊆ D ∧ reserve.card ≤ 4 ∧
    ∀ j ∈ separate, ∃ x ∈ reserve, x ∈ six ∧ good j x = true ∧
      ∃ y ∈ reserve, y ∈ nine ∧ good j y = true := by decide +kernel

end
end MenuChoice

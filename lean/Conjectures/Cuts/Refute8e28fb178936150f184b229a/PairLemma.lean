import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Common

namespace KAO
open Finset
namespace CutPair

def sep (U : Finset ℕ) (x y : ℕ) : Prop := x ∈ U ↔ y ∉ U

lemma fromOne {x y : ℕ} {U : Finset ℕ} (ne : x ≠ y)
    (h : (U ∩ {x,y}).card = 1) : sep U x y := by
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  have ax : x ∈ U ↔ x = a := by
    simpa using (show x ∈ U ∩ {x,y} ↔ x ∈ ({a} : Finset ℕ) from by rw [ha])
  have ay : y ∈ U ↔ y = a := by
    simpa using (show y ∈ U ∩ {x,y} ↔ y ∈ ({a} : Finset ℕ) from by rw [ha])
  have aa : a ∈ U ∩ {x,y} := by rw [ha]; simp
  have e := mem_insert.mp (mem_inter.mp aa).2
  rw [mem_singleton] at e
  unfold sep
  grind

lemma pass {t u : ℕ} {U V : Finset ℕ} (hu : sep U t u) (hv : sep V t u) :
    fits t U V := by
  unfold sep at hu hv
  constructor
  · intro dis
    rw [mem_union]
    by_contra! h
    exact disjoint_left.mp dis (show u ∈ U by tauto) (show u ∈ V by tauto)
  · intro sub
    exact or_iff_not_imp_left.mpr fun h => hu.mpr fun a => hv.mp (not_not.mp h) (sub a)

lemma trace {t u : ℕ} {U T : Finset ℕ} (ht : t ∈ T) (hu : u ∈ T)
    (h : sep U t u) : sep (U ∩ T) t u := by
  simpa only [sep,mem_inter,ht,hu,and_true] using h

lemma exceptional (r : ℕ → Finset ℕ) (hinj : Set.InjOn r (↑I : Set ℕ))
    (P : Finset ℕ → Prop) [DecidablePred P]
    (h : ¬ 2 ≤ ((I.image r).filter P).card) :
    ∃ e : ℕ, ∀ i ∈ I, i ≠ e → ¬ P (r i) := by
  by_cases w : ∃ i ∈ I, P (r i)
  · obtain ⟨e,he,pe⟩ := w
    refine ⟨e,fun i hi ne hp => ne (hinj hi he ?_)⟩
    exact card_le_one.mp (show ((I.image r).filter P).card ≤ 1 by omega)
      _ (mem_filter.mpr ⟨mem_image_of_mem r hi,hp⟩)
      _ (mem_filter.mpr ⟨mem_image_of_mem r he,pe⟩)
  exact ⟨0,fun i hi _ hp => w ⟨i,hi,hp⟩⟩

/- A point with a mate on the opposite side in every surviving separating
row satisfies both tests, including the one restricted to the support. -/
lemma exclusion {r : ℕ → Finset ℕ} (ho : pairOK r)
    {e x y z : ℕ} {T : Finset ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (xy : x ≠ y)
    (hz : z ∈ T) (zx : z ≠ x) (zy : z ≠ y) (td : T ⊆ D)
    (mates : ∀ t ∈ T, ∃ u ∈ T, ∀ i ∈ I, i ≠ e → sep (r i) x y → sep (r i) t u) : False := by
  have sub : T ⊆ ({x,y} : Finset ℕ) := by
    apply ho e x hx y hy xy T td
    intro t ht i hi ei oi j hj ej oj
    obtain ⟨u,hu,h⟩ := mates t ht
    have a := h i hi ei (fromOne xy oi)
    have b := h j hj ej (fromOne xy oj)
    exact ⟨pass a b,pass (trace ht hu a) (trace ht hu b)⟩
  exact (show z ∉ ({x,y} : Finset ℕ) by simp [zx,zy]) (sub hz)
end CutPair

open CutPair in
lemma passPairs (r : ℕ → Finset ℕ) (ho : pairOK r) (hinj : Set.InjOn r (↑I : Set ℕ)) :
    let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
    let H := I.image r
    ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
      ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
        2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card := by
  intro se H x hx y hy z hz xy xz yz
  constructor
  · by_contra bad
    obtain ⟨e,he⟩ := exceptional r hinj (fun U => se U x y ∧ se U x z) bad
    apply exclusion ho (e:=e) (T:={x,y,z}) hx hy xy (by simp) xz.symm yz.symm
      (by simp [insert_subset_iff,hx,hy,hz])
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with ht|ht|ht <;> subst t
    · exact ⟨y,by simp,fun _ _ _ a => a⟩
    · refine ⟨x,by simp,fun i _ _ a => ?_⟩
      unfold CutPair.sep at a ⊢
      tauto
    · refine ⟨y,by simp,fun i hi ie a => ?_⟩
      have n : ¬ CutPair.sep (r i) x z := fun b => he i hi ie ⟨a,b⟩
      unfold CutPair.sep at a n ⊢
      tauto
  · intro w hw _wx _wy _wz
    by_contra bad
    obtain ⟨e,he⟩ := exceptional r hinj (fun U => se U x y ∧ ¬ se U z w) bad
    apply exclusion ho (e:=e) (T:={x,y,z,w}) hx hy xy (by simp) xz.symm yz.symm
      (by simp [insert_subset_iff,hx,hy,hz,hw])
    have zw : ∀ i ∈ I, i ≠ e → CutPair.sep (r i) x y → CutPair.sep (r i) z w :=
      fun i hi ie a => Classical.byContradiction fun b => he i hi ie ⟨a,b⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with ht|ht|ht|ht <;> subst t
    · exact ⟨y,by simp,fun _ _ _ a => a⟩
    · refine ⟨x,by simp,fun i _ _ a => ?_⟩
      unfold CutPair.sep at a ⊢
      tauto
    · exact ⟨w,by simp,zw⟩
    · refine ⟨z,by simp,fun i hi ie a => ?_⟩
      have b := zw i hi ie a
      unfold CutPair.sep at b ⊢
      tauto

end KAO

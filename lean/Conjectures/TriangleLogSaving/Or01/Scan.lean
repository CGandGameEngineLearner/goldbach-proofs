import Conjectures.TriangleLogSaving.Or01.ScanKey
import Conjectures.TriangleLogSaving.Or01.ScanChecked

namespace OR01
open Finset
open scoped Classical
namespace Triples

/- If two masks meet in exactly one bit, any projection of that
   intersection is either empty or a singleton. The check on wide
   alternatives rules this out, leaving only pairs with at least one
   narrow alternative. No popcount formula for narrow is required. -/
private lemma projection {a b : ℕ} (m : ℕ) (h : one (a &&& b) = true) :
    peel ((m &&& a) &&& (m &&& b)) = 0 := by
  have eq : ((m &&& a) &&& (m &&& b)) = (m &&& (a &&& b)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases m.testBit i <;> rfl
  rw [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo] at h
  obtain ⟨i,hi⟩ := h
  rw [eq,hi,Nat.and_comm,Nat.two_pow_and]
  cases m.testBit i with
  | false => simp [peel]
  | true => simp [peel]

private lemma retain {x : ℕ} {y u : ℕ × ℕ} (hx : check x = true)
    (hy : y ∈ others x) (hu : u ∈ others x) (onehit : one (y.2 &&& u.2) = true) :
    u ∈ options x y := by
  unfold options
  split
  · exact hu
  rename_i hny
  refine List.mem_filter.mpr ⟨hu,?_⟩
  by_contra hnu
  have wm {v : ℕ × ℕ} (hv : v ∈ others x) (h : ¬ narrow (column x &&& v.2) = true) :
      column x &&& v.2 ∈ wide x := by
    apply List.mem_eraseDups.mpr
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,hv,rfl⟩,by simp [h]⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hx _ (wm hy hny)) _ (wm hu hnu)
  exact (bne_iff_ne.mp h) (projection (column x) onehit)

private lemma indices : (List.range 19).flatMap block = List.range 171 := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private lemma joined : (List.range 19).flatMap target = singles := by
  apply beq_iff_eq.mp
  decide +kernel

private lemma complete : (List.range 171).flatMap emit = singles := by
  rw [← indices,List.flatMap_assoc,← joined]
  apply List.flatMap_congr
  intro b hb
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (verified b (List.mem_range.mp hb))).2

private lemma checked {x : ℕ} (hx : x ∈ List.range 171) : check x = true := by
  rw [← indices] at hx
  obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (verified b (List.mem_range.mp hb))).1 x hx

private lemma shape (x y u : ℕ) :
    (x,y,x,u) ∈ tests ↔ x ∈ D ∧ y ∈ D ∧ u ∈ D ∧ y < u ∧ y ≠ x ∧ u ≠ x := by
  have bad : ({x,y,x,u} : Finset ℕ).card ≠ 4 := by
    have e : ({x,y,x,u} : Finset ℕ) = {x,y,u} := by ext i; simp; tauto
    rw [e]
    have := card_insert_le x ({y,u} : Finset ℕ)
    have h := card_insert_le y ({u} : Finset ℕ)
    rw [card_singleton] at h
    omega
  simp only [tests,mem_filter,mem_product,bad,ne_eq]
  grind

private lemma assoc_mem {x y : ℕ} (hy : y ∈ D) (ne : y ≠ x) :
    (y,column x ^^^ column y) ∈ others x := by
  apply List.mem_map.mpr
  exact ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hy),bne_iff_ne.mpr ne⟩,rfl⟩

private lemma from_other {x y m : ℕ} (h : (y,m) ∈ others x) :
    y ∈ D ∧ y ≠ x ∧ m = (column x ^^^ column y) := by
  obtain ⟨z,hz,e⟩ := List.mem_map.mp h
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hz
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨mem_range.mpr (List.mem_range.mp h1),bne_iff_ne.mp h2,rfl⟩

private lemma option_mem {x : ℕ} {y u : ℕ × ℕ} (hu : u ∈ options x y) :
    u ∈ others x := by
  unfold options at hu
  split at hu
  · exact hu
  · exact (List.mem_filter.mp hu).1

private lemma single_shape (T : Finset Trial)
    (form : ∀ x y u : ℕ, (x,y,x,u) ∈ T ↔
      x ∈ D ∧ y ∈ D ∧ u ∈ D ∧ y < u ∧ y ≠ x ∧ u ≠ x)
    (t : ℕ × ℕ × ℕ × ℕ) : t ∈ singles ↔
    t ∈ T ∧ t.1 = t.2.2.1 ∧ count B t = 1 ∧ t ∉ P := by
  rw [← complete,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,hw⟩
    obtain ⟨⟨y,a⟩,hy,hj⟩ := List.mem_flatMap.mp hw
    obtain ⟨⟨u,b⟩,hu,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hop,hv⟩ := List.mem_filter.mp hu
    obtain ⟨hboth,hnp⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨hlt,hone⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨hy',nxy,rfl⟩ := from_other hy
    obtain ⟨hu',nxu,rfl⟩ := from_other (option_mem hop)
    have hx' : x ∈ D := mem_range.mpr (List.mem_range.mp hx)
    exact ⟨(form x y u).mpr ⟨hx',hy',hu',of_decide_eq_true hlt,nxy,nxu⟩,
      rfl,(one_iff hx' hy' hu').mp hone,of_decide_eq_true hnp⟩
  · rcases t with ⟨x,y,z,u⟩
    rintro ⟨ht,e,hc,hn⟩
    change x = z at e
    subst z
    obtain ⟨hx,hy,hu,hlt,nxy,nxu⟩ := (form x y u).mp ht
    have ix := List.mem_range.mpr (mem_range.mp hx)
    have iy := assoc_mem hy nxy
    have iu := assoc_mem hu nxu
    have ha := (one_iff hx hy hu).mpr hc
    refine ⟨x,ix,List.mem_flatMap.mpr ⟨_,iy,List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨retain (checked ix) iy iu ha,?_⟩,rfl⟩⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hlt,ha⟩,
      decide_eq_true hn⟩

private lemma drop_bound {A C F : Prop} {n : ℕ} :
    ((A ∧ n < 2) ∧ C ∧ n = 1 ∧ F) ↔ A ∧ C ∧ n = 1 ∧ F := by
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,by rw [h.2.2.1]; decide⟩,h.2⟩

end Triples

theorem scan :
    (gaps.filter fun t => t.1 = t.2.2.1 ∧ count B t = 1 ∧ t ∉ P) = singles.toFinset := by
  ext t
  rw [mem_filter,gaps,mem_filter,List.mem_toFinset,
    Triples.single_shape tests Triples.shape,Triples.drop_bound]

end OR01

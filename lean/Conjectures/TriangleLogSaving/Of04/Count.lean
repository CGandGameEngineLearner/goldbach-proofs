import Conjectures.TriangleLogSaving.Of04.Fans
import Conjectures.TriangleLogSaving.Of04.Geometry
import Conjectures.TriangleLogSaving.Of04.Limits

namespace OF04
open Finset OA07Frame OF02Frame OF05
open scoped Classical
noncomputable section

def double (x : ℕ) (e : Edge) : Finset (Finset ℕ) := {{x,e.1},{x,e.2}}

lemma edge_set (x y : ℕ) : pairSet (edge x y) = {x,y} := by
  rcases le_total x y with h | h
  · simp [edge,pairSet,min_eq_left h,max_eq_right h]
  · simp [edge,pairSet,min_eq_right h,max_eq_left h,pair_comm y x]

lemma neighbour {t : Bool} {x y : ℕ} (hx : x ∈ D) :
    y ∈ neighbours t x ↔ edge x y ∈ candidates t := by
  rw [in_list,neighbours,List.mem_filter,List.mem_range]
  simp only [edge,D,mem_range] at *
  constructor
  · rintro ⟨hy, ha⟩
    exact ⟨by omega, by omega, ha⟩
  · rintro ⟨_, _, ha⟩
    exact ⟨by omega, ha⟩

lemma end_ne {t : Bool} {x y : ℕ} (hy : edge x y ∈ candidates t) : x ≠ y := by
  have hl := (basic hy).2.2
  intro h
  subst y
  simp [edge] at hl

lemma common_ne {x y z : ℕ} (hy : x ≠ y) (_hz : x ≠ z) (hne : y ≠ z) :
    ({x,y} : Finset ℕ) ≠ {x,z} := by
  intro h
  have hmem : y ∈ ({x,z} : Finset ℕ) := by rw [← h]; simp
  simp [hy.symm,hne] at hmem

lemma shared (x y z : ℕ) : apart (edge x y) (edge x z) = false := by
  rw [← Bool.not_eq_true,sep_iff,edge_set,edge_set]
  exact fun h => disjoint_left.mp h (by simp : x ∈ ({x,y} : Finset ℕ)) (by simp)

lemma fan_mem {t : Bool} {x y z : ℕ} :
    (y,z) ∈ fan t x ↔ y ∈ neighbours t x ∧ z ∈ neighbours t x ∧
      y < z ∧ test t false (edge x y) (edge x z) = true := by
  simp [fan,partners,and_assoc]

lemma other_end {t : Bool} {x : ℕ} {C} (hx : x ∈ D) (hm : x ∈ C) (hc : One t C) :
    ∃ y ∈ neighbours t x, C = {x,y} := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := from_cut hc
  have hl : a < b := (basic h).2.2
  simp only [pairSet,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ⟨b,(neighbour hx).mpr (by simpa [edge,min_eq_left hl.le,max_eq_right hl.le] using h),rfl⟩
  · refine ⟨a,(neighbour hx).mpr ?_,pair_comm _ _⟩
    simpa [edge,min_eq_right hl.le,max_eq_left hl.le] using h

lemma to_fan {t : Bool} {x y z : ℕ} (hx : x ∈ D)
    (hy : y ∈ neighbours t x) (hz : z ∈ neighbours t x)
    (hlt : y < z) (hw : works t {{x,y},{x,z}}) : (y,z) ∈ fan t x := by
  refine fan_mem.mpr ⟨hy,hz,hlt,?_⟩
  have cy := (neighbour hx).mp hy
  have cz := (neighbour hx).mp hz
  rw [← shared x y z]
  apply necessary cy cz
  · rw [edge_set,edge_set]
    exact common_ne (end_ne cy) (end_ne cz) hlt.ne
  · rwa [edge_set,edge_set]

lemma fan_image {t : Bool} {x : ℕ} (hx : x ∈ D) :
    (fan t x).toFinset.image (double x) = hubs t x := by
  ext H
  have hhub : H ∈ hubs t x ↔ ((H ⊆ cutsS ∧ H.card = 2) ∧ works t H) ∧ ∀ C ∈ H, x ∈ C := by
    simp only [hubs, solutions, mem_filter, mem_powersetCard]
  rw [mem_image, hhub]
  constructor
  · rintro ⟨⟨y,z⟩,hm,rfl⟩
    obtain ⟨hy,hz,hl,ht⟩ := fan_mem.mp (List.mem_toFinset.mp hm)
    have cy := (neighbour hx).mp hy
    have cz := (neighbour hx).mp hz
    have hn := common_ne (end_ne cy) (end_ne cz) hl.ne
    have h1 := (one cy).1
    have h2 := (one cz).1
    rw [edge_set] at h1 h2
    dsimp only [double]
    refine ⟨⟨⟨insert_subset h1 (singleton_subset_iff.mpr h2),card_pair hn⟩,?_⟩,?_⟩
    · rw [← edge_set x y,← edge_set x z]
      apply sufficient cy cz
      · rwa [edge_set,edge_set]
      · rwa [shared]
    · simp
  · rintro ⟨⟨⟨hc,hsize⟩,hw⟩,hh⟩
    obtain ⟨C,E,hne,rfl⟩ := card_eq_two.mp hsize
    have hC := hc (mem_insert_self C {E})
    have hE := hc (mem_insert_of_mem (mem_singleton_self E))
    have h1 := must_one hC hE hne hw
    have h2 := must_one hE hC hne.symm (Finset.pair_comm C E ▸ hw)
    obtain ⟨y,hy,rfl⟩ := other_end hx (hh C (by simp)) h1
    obtain ⟨z,hz,rfl⟩ := other_end hx (hh E (by simp)) h2
    have hyz : y ≠ z := fun he => hne (he ▸ rfl)
    rcases lt_or_gt_of_ne hyz with hl | hl
    · exact ⟨(y,z),List.mem_toFinset.mpr (to_fan hx hy hz hl hw),rfl⟩
    · exact ⟨(z,y),List.mem_toFinset.mpr (to_fan hx hz hy hl (Finset.pair_comm ({x,y} : Finset ℕ) ({x,z} : Finset ℕ) ▸ hw)),Finset.pair_comm _ _⟩

lemma fan_nodup (t : Bool) (x : ℕ) : (fan t x).Nodup := by
  unfold fan
  rw [List.nodup_flatMap]
  refine ⟨fun y _ => List.Nodup.map (fun a b h => congrArg Prod.snd h)
    ((List.nodup_range.filter _).filter _), ?_⟩
  apply ((List.nodup_range (n := 171)).filter _).imp
  intro a b h
  apply List.disjoint_left.mpr
  intro p ha hb
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, _, he⟩ := List.mem_map.mp hb
  exact h (congrArg Prod.fst he.symm)

lemma hub_count (t : Bool) {x : ℕ} (hx : x ∈ D) :
    (hubs t x).card = (fan t x).length := by
  have hinj : Set.InjOn (double x) (↑(fan t x).toFinset : Set Edge) := by
    rintro ⟨a,b⟩ h ⟨u,v⟩ h' he
    obtain ⟨ha,hb,hab,_⟩ := fan_mem.mp (List.mem_toFinset.mp h)
    obtain ⟨hu,hv,huv,_⟩ := fan_mem.mp (List.mem_toFinset.mp h')
    have hxa := end_ne ((neighbour hx).mp ha)
    have hxb := end_ne ((neighbour hx).mp hb)
    have hxu := end_ne ((neighbour hx).mp hu)
    have hxv := end_ne ((neighbour hx).mp hv)
    have h1 : ({x,a} : Finset ℕ) ∈ double x (u,v) := by rw [← he]; simp [double]
    have h2 : ({x,b} : Finset ℕ) ∈ double x (u,v) := by rw [← he]; simp [double]
    simp only [double,mem_insert,mem_singleton] at h1 h2
    have h3 := fun h => common_ne hxa hxu h
    have h4 := fun h => common_ne hxa hxv h
    have h5 := fun h => common_ne hxb hxu h
    have h6 := fun h => common_ne hxb hxv h
    grind
  rw [← fan_image hx,card_image_of_injOn hinj,List.toFinset_card_of_nodup (fan_nodup t x)]

end
end OF04

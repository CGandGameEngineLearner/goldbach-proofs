import Conjectures.TriangleLogSaving.Oj02.OptFold

namespace OJ.Opt
open Finset Verify

def tests : List ℕ := [
  0x7f3ca1858e11aef079d144e25c322289f211d6d9ac5, 0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,
  0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0, 0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem checks :
    tests.all (fun w => !fast full w &&
      (List.range 175).all (fun j => decide (j ∈ L) || !fast (M j) w)) = true := by
  decide +kernel

def pack (x y z : ℕ) : ℕ := 2^x ||| 2^y ||| 2^z

/- The inequalities restrict the check to the 1330 unordered triples. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem screen : ∀ j ∈ [30,175], ∀ x ∈ X, ∀ y ∈ X, x < y → ∀ z ∈ X, y < z →
    (tests.all fun w => !fast (M j ^^^ pack x y z) w) = true → pack x y z ∈ choices j := by
  decide +kernel

open scoped Classical

theorem test_law {w : ℕ} (hw : w ∈ tests) : bitsView w ∈ laws := by
  have h := List.all_eq_true.mp checks w hw
  simp only [fast_eq,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq] at h
  have sub : bitsView w ⊆ D := filter_subset _ _
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,?_,?_⟩
  · have e := (dot_spec sub full_eq (view_eq w)).mp h.1
    rwa [inter_eq_right.mpr sub] at e
  · intro U hU
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
    obtain ⟨hj,hL⟩ := mem_sdiff.mp hj
    exact (dot_spec sub (original hj) (view_eq w)).mp ((h.2 j (mem_range.mp hj)).resolve_left hL)

theorem pack_spec {x y z : ℕ} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    bitsView (pack x y z) = {x,y,z} := by
  ext a
  simp only [bitsView, mem_filter, pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, mem_insert, mem_singleton]
  have h1 := XD hx
  have h2 := XD hy
  have h3 := XD hz
  grind

private theorem sorted {t : Finset ℕ} (hc : t.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ t = {x,y,z} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_gt_of_ne hyz with h' | h'
    · exact ⟨x,y,z,h,h',rfl⟩
    rcases lt_or_gt_of_ne hxz with h'' | h''
    · exact ⟨x,z,y,h'',h',by ext; simp; tauto⟩
    · exact ⟨z,x,y,h'',h,by ext; simp; tauto⟩
  · rcases lt_or_gt_of_ne hxz with h' | h'
    · exact ⟨y,x,z,h,h',by ext; simp; tauto⟩
    rcases lt_or_gt_of_ne hyz with h'' | h''
    · exact ⟨y,z,x,h'',h',by ext; simp; tauto⟩
    · exact ⟨z,y,x,h'',h,by ext; simp; tauto⟩

theorem as_pack {t : Finset ℕ} (hs : t ⊆ X) (hc : t.card = 3) :
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ ∃ z ∈ X, y < z ∧ t = bitsView (pack x y z) := by
  obtain ⟨x,y,z,hxy,hyz,rfl⟩ := sorted hc
  have hx := hs (mem_insert_self _ _)
  have hy := hs (mem_insert_of_mem (mem_insert_self _ _))
  have hz := hs (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  exact ⟨x,hx,y,hy,hxy,z,hz,hyz,(pack_spec hx hy hz).symm⟩

end OJ.Opt

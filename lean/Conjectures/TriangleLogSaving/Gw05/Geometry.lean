import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Basic

namespace GW5

open Finset

private def geoCheck (lo : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l =>
      decide (lo < x ∧ x ≤ 10722819 ∧ x % 3 = 0 ∧ x ≠ 10711197) && geoCheck x l

private theorem geoSound (lo : ℕ) (l : List ℕ) (h : geoCheck lo l = true) :
    l.Nodup ∧ ∀ x ∈ l, lo < x ∧ x ≤ 10722819 ∧ x % 3 = 0 ∧ x ≠ 10711197 := by
  induction l generalizing lo with
  | nil => simp
  | cons y l ih =>
    rw [geoCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, ht⟩ := h
    obtain ⟨hn, hp⟩ := ih y ht
    refine ⟨List.nodup_cons.mpr ⟨fun hy => (lt_irrefl y) (hp y hy).1, hn⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hd
    · exact ⟨lt_trans hd.1 (hp x hx).1, (hp x hx).2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem geoData : geoCheck 8000048 xs = true := by decide +kernel

theorem geoX {x : ℕ} (hx : x ∈ X) :
    8000048 < x ∧ x ≤ 10722819 ∧ x % 3 = 0 ∧ x ≠ 10711197 :=
  (geoSound 8000048 xs geoData).2 x (List.mem_toFinset.mp hx)

theorem xsNodup : xs.Nodup := (geoSound 8000048 xs geoData).1

theorem Xcard : X.card = 215 := by
  rw [X, List.toFinset_card_of_nodup xsNodup]
  decide +kernel

theorem Xbounds : X ⊆ Finset.Icc 8000049 10722819 := by
  intro x hx
  exact mem_Icc.mpr ⟨(geoX hx).1, (geoX hx).2.1⟩

theorem Xlo : 8000049 ∈ X := by
  apply List.mem_toFinset.mpr
  decide +kernel

set_option maxRecDepth 4096 in
theorem Xhi : 10722819 ∈ X := by
  apply List.mem_toFinset.mpr
  decide +kernel

theorem XdisC : Disjoint X (shift X c) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy, he⟩ := mem_image.mp hy
  have h₁ := geoX hx
  have h₂ := geoX hy
  unfold c at he
  omega

theorem KdisA : Disjoint K (shift X a) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy, he⟩ := mem_image.mp hy
  have h₁ := geoX hy
  unfold a at he
  rcases mem_union.mp hx with hx | hx
  · have h₂ := geoX hx
    omega
  · obtain ⟨z, hz, hf⟩ := mem_image.mp hx
    have h₂ := geoX hz
    unfold c at hf
    omega

theorem KdisB : Disjoint K (shift X b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy, he⟩ := mem_image.mp hy
  have h₁ := geoX hy
  unfold b at he
  rcases mem_union.mp hx with hx | hx
  · have h₂ := geoX hx
    omega
  · obtain ⟨z, hz, hf⟩ := mem_image.mp hx
    have h₂ := geoX hz
    unfold c at hf
    omega

theorem AdisB : Disjoint (shift X a) (shift X b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy, he⟩ := mem_image.mp hy
  obtain ⟨z, hz, hf⟩ := mem_image.mp hx
  have h₁ := geoX hy
  have h₂ := geoX hz
  unfold b at he
  unfold a at hf
  omega

theorem SdisB : Disjoint S (shift X b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_union.mp hx with hx | hx
  · exact Finset.disjoint_left.mp KdisB hx hy
  · exact Finset.disjoint_left.mp AdisB hx hy

private theorem geoShiftCard (t : ℕ) : (shift X t).card = 215 := by
  have hi : Function.Injective (fun x : ℕ => x + t) := fun _ _ h => Nat.add_right_cancel h
  rw [shift, Finset.card_image_of_injective _ hi, Xcard]

private theorem geoKCard : K.card = 430 := by
  rw [K, card_union_of_disjoint XdisC, Xcard, geoShiftCard]

theorem Scard : S.card = 645 := by
  rw [S, card_union_of_disjoint KdisA, geoKCard, geoShiftCard]

theorem Tcard : T.card = 645 := by
  rw [T, card_union_of_disjoint KdisB, geoKCard, geoShiftCard]

theorem unionCard : (S ∪ T).card = 860 := by
  have hk : K ⊆ S := fun _ hx => mem_union.mpr (Or.inl hx)
  rw [T, ← Finset.union_assoc, Finset.union_eq_left.mpr hk,
    card_union_of_disjoint SdisB, Scard, geoShiftCard]

theorem Vcard (x : ℕ) (hx : x ∈ X) : (V x).card = 645 := by
  have ha : x + a ∈ S := mem_union.mpr (Or.inr (mem_image.mpr ⟨x, hx, rfl⟩))
  have hb : x + b ∈ shift X b := mem_image.mpr ⟨x, hx, rfl⟩
  have hn : x + b ∉ S.erase (x + a) := fun h =>
    Finset.disjoint_left.mp SdisB (mem_of_mem_erase h) hb
  rw [V, card_insert_of_notMem hn, card_erase_of_mem ha, Scard]

private theorem geoT {x : ℕ} (hx : x ∈ T) :
    (8000049 ≤ x ∧ x ≤ 15999019) ∧
    (x ≤ 10739479 ∨ (13276249 ≤ x ∧ x ≠ 15987397)) := by
  rcases mem_union.mp hx with hk | hb
  · rcases mem_union.mp hk with hx | hc
    · have h := geoX hx
      omega
    · obtain ⟨y, hy, he⟩ := mem_image.mp hc
      have h := geoX hy
      unfold c at he
      omega
  · obtain ⟨y, hy, he⟩ := mem_image.mp hb
    have h := geoX hy
    unfold b at he
    omega

theorem notCong : ¬ cong S T := by
  rintro ⟨u, s, hs, he⟩
  have hi (x : ℕ) (hx : x ∈ S) : ∃ z ∈ T, u + s * (x : ℤ) = (z : ℤ) :=
    (he _).mp ⟨x, hx, rfl⟩
  have hl : 8000049 ∈ S := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl Xlo)))
  have hr : 10722819 + c ∈ S :=
    mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨_, Xhi, rfl⟩))))
  obtain ⟨z₀, hz₀, e₀⟩ := hi _ hl
  obtain ⟨z₁, hz₁, e₁⟩ := hi _ hr
  have h₀ := (geoT hz₀).1
  have h₁ := (geoT hz₁).1
  unfold c at e₁
  rcases hs with rfl | rfl
  · have hm : 8000049 + a ∈ S := mem_union.mpr (Or.inr (mem_image.mpr ⟨_, Xlo, rfl⟩))
    obtain ⟨z, hz, ez⟩ := hi _ hm
    have h := (geoT hz).2
    unfold a at ez
    omega
  · have hm : 8011671 ∈ X := by
      apply List.mem_toFinset.mpr
      decide +kernel
    obtain ⟨z, hz, ez⟩ := hi 8011671 (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hm))))
    have h := (geoT hz).2
    omega

end GW5

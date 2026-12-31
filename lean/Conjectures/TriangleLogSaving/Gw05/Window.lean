import Conjectures.TriangleLogSaving.Gw05.Layers
import Conjectures.TriangleLogSaving.Gw05.Peel

namespace GW5
open Finset

-- Coordinates relative to the fixed left endpoint.
private def starts := xs.map (fun x => x - 8000049)
private def ends := xs.map (fun x => 10722819 - x)
private def shifts : List ℕ := [0, a, b, c]
private def frames := pile shifts (pile starts 1)
private def spectrum := pile shifts (pile shifts (pile ends (pile starts 1)))

private lemma pile_iff (ds : List ℕ) (p j : ℕ) :
    (pile ds p).testBit j = true ↔
    ∃ t ∈ ds, t ≤ j ∧ p.testBit (j-t) = true := by
  induction ds with
  | nil => simp [pile, Nat.zero_testBit]
  | cons e es ih =>
    rw [pile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨t,ht,h⟩)
      · exact ⟨e, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, h⟩
    · rintro ⟨t, ht, h⟩
      rcases ht with rfl | ht
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, h⟩

private lemma add_pile {l : List ℕ} {t p j : ℕ} (ht : t ∈ l)
    (hp : p.testBit j = true) : (pile l p).testBit (j+t) = true := by
  exact (pile_iff l p _).mpr ⟨t, ht, by omega, by simpa only [Nat.add_sub_cancel] using hp⟩

private lemma parts {x : ℕ} (hx : x ∈ envelope) : ∃ u ∈ X, ∃ t ∈ shifts, u+t=x := by
  rcases mem_union.mp hx with hs | ht
  · rcases mem_union.mp hs with hk | ha
    · rcases mem_union.mp hk with hu | hc
      · exact ⟨x, hu, 0, by simp [shifts], rfl⟩
      · obtain ⟨u,hu,hu'⟩ := mem_image.mp hc
        exact ⟨u,hu,c,by simp [shifts],hu'⟩
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp ha
      exact ⟨u,hu,a,by simp [shifts],hu'⟩
  · rcases mem_union.mp ht with hk | hb
    · rcases mem_union.mp hk with hu | hc
      · exact ⟨x, hu, 0, by simp [shifts], rfl⟩
      · obtain ⟨u,hu,hu'⟩ := mem_image.mp hc
        exact ⟨u,hu,c,by simp [shifts],hu'⟩
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp hb
      exact ⟨u,hu,b,by simp [shifts],hu'⟩

private lemma complement {t : ℕ} (ht : t ∈ shifts) : c-t ∈ shifts ∧ t ≤ 5276200 := by
  simp only [shifts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide +kernel

private lemma in_frame {x : ℕ} (hx : 8000049 ≤ x)
    (hf : frames.testBit (x-8000049) = true) : x ∈ envelope := by
  obtain ⟨t, ht, hj, hy⟩ := (pile_iff shifts (pile starts 1) _).mp hf
  obtain ⟨u,hu,hv,hz⟩ := (pile_iff starts 1 _).mp hy
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
  obtain ⟨y, hys, rfl⟩ := List.mem_map.mp hu
  have hY : y ∈ X := List.mem_toFinset.mpr hys
  have h0 := mem_Icc.mp (Xbounds hY)
  have eq : y+t=x := by omega
  simp only [shifts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inl (mem_union.mpr (Or.inl (show x ∈ X by rw [← eq]; exact hY))))))
  · exact mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inr (mem_image.mpr ⟨y,hY,eq⟩))))
  · exact mem_union.mpr (Or.inr (mem_union.mpr
      (Or.inr (mem_image.mpr ⟨y,hY,eq⟩))))
  · have hK : x ∈ K := mem_union.mpr (Or.inr (mem_image.mpr ⟨y,hY,eq⟩))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hK)))

private lemma distance_bit {x y : ℕ} (hx : x ∈ envelope) (hy : y ∈ envelope) :
    spectrum.testBit (7998970+x-y) = true := by
  obtain ⟨u,hu,t,ht,ex⟩ := parts hx
  obtain ⟨v,hv,w,hw,ey⟩ := parts hy
  have hu' := mem_Icc.mp (Xbounds hu)
  have hv' := mem_Icc.mp (Xbounds hv)
  have h₁ : u-8000049 ∈ starts :=
    List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu, rfl⟩
  have h₂ : 10722819-v ∈ ends :=
    List.mem_map.mpr ⟨v, List.mem_toFinset.mp hv, rfl⟩
  obtain ⟨hw', hle⟩ := complement hw
  have e : 7998970+x-y = 0+(u-8000049)+(10722819-v)+t+(c-w) := by
    unfold c
    omega
  rw [e]
  exact add_pile hw' (add_pile ht (add_pile h₂ (add_pile h₁ Nat.testBit_one_zero)))

private def around (y : ℕ) := spectrum >>> (15999019-y)
private def edges := around 8000049 &&& around 15999019
private def three := edges &&& around 8011671
private def six := three &&& around 15987217 &&& around 15982813 &&& around 15980839

-- One product of supports. No enumeration of subsets or distance trees.
set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem gates :
    (edges &&& (edges >>> 7987348)) = (1 ||| (1 <<< 11622)) ∧
    (three &&& (three >>> 7987168)) = 1 ∧
    (three &&& (three >>> 7982764)) = 1 ∧
    (three &&& (three >>> 7980790)) = 1 ∧ six = frames := by
  decide +kernel

private theorem known_diff {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d) {x y : ℕ} (hx : x ∈ Y) (hy : y ∈ Y)
    (hlt : y < x) : ∃ u ∈ envelope, ∃ v ∈ envelope, u = v+(x-y) := by
  have h : 0 < R Y (x-y) := card_pos.mpr
    ⟨y, mem_filter.mpr ⟨hy, by rw [Nat.add_sub_of_le hlt.le]; exact hx⟩⟩
  rw [← he _ (by omega)] at h
  unfold R at h
  obtain ⟨v,hv⟩ := card_pos.mp h
  obtain ⟨hv,hu⟩ := mem_filter.mp hv
  exact ⟨_, hf hu, v, hf hv, rfl⟩

private theorem near_bit {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d) {x y : ℕ} (hx : x ∈ Y) (hy : y ∈ Y) :
    (around y).testBit (x-8000049) = true := by
  have bx := mem_Icc.mp (hb hx)
  have by' := mem_Icc.mp (hb hy)
  rw [around, Nat.testBit_shiftRight]
  rcases lt_trichotomy y x with h | h | h
  · obtain ⟨u,hu,v,hv,e⟩ := known_diff hf he hx hy h
    rw [show 15999019-y+(x-8000049) = 7998970+u-v by omega]
    exact distance_bit hu hv
  · have h0 : 8000049 ∈ envelope :=
      mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl Xlo)))))
    rw [show 15999019-y+(x-8000049) = 7998970+8000049-8000049 by omega]
    exact distance_bit h0 h0
  · obtain ⟨u,hu,v,hv,e⟩ := known_diff hf he hy hx h
    rw [show 15999019-y+(x-8000049) = 7998970+v-u by omega]
    exact distance_bit hv hu

private theorem edge_bit {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (hl : 8000049 ∈ Y) (hr : 15999019 ∈ Y) {u : ℕ}
    (hu : u ∈ Y) : edges.testBit (u-8000049) = true := by
  rw [edges, Nat.testBit_and, near_bit hf hb he hu hl, near_bit hf hb he hu hr] <;> rfl

private theorem three_bit {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (hl : 8000049 ∈ Y) (hr : 15999019 ∈ Y) (hz : 8011671 ∈ Y)
    {u : ℕ} (hu : u ∈ Y) : three.testBit (u-8000049) = true := by
  rw [three, Nat.testBit_and, edge_bit hf hb he hl hr hu, near_bit hf hb he hu hz] <;> rfl

private lemma doubled {u d mask : ℕ} (h : 8000049 ≤ u)
    (hu : mask.testBit (u-8000049) = true)
    (hv : mask.testBit (u+d-8000049) = true) :
    (mask &&& (mask >>> d)).testBit (u-8000049) = true := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    show d+(u-8000049) = u+d-8000049 by omega, hu, hv] <;> rfl

theorem pin0 {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (hl : 8000049 ∈ Y) (hr : 15999019 ∈ Y)
    {u : ℕ} (hu : u ∈ Y) (hv : u+7987348 ∈ Y) : u = 8000049 ∨ u = 8011671 := by
  have lo := (mem_Icc.mp (hb hu)).1
  have h := doubled (d := 7987348) lo (edge_bit hf hb he hl hr hu) (edge_bit hf hb he hl hr hv)
  rw [gates.1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  omega

theorem pin1 {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (hl : 8000049 ∈ Y) (hr : 15999019 ∈ Y) (hz : 8011671 ∈ Y)
    {u d : ℕ} (hd : d = 7987168 ∨ d = 7982764 ∨ d = 7980790)
    (hu : u ∈ Y) (hv : u+d ∈ Y) : u = 8000049 := by
  have lo := (mem_Icc.mp (hb hu)).1
  have h := doubled (d := d) lo (three_bit hf hb he hl hr hz hu) (three_bit hf hb he hl hr hz hv)
  have g : (three &&& (three >>> d)) = 1 := by
    rcases hd with rfl | rfl | rfl
    · exact gates.2.1
    · exact gates.2.2.1
    · exact gates.2.2.2.1
  rw [g, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  omega

theorem pinAll {F Y : Finset ℕ} (hf : F ⊆ envelope)
    (hb : Y ⊆ Icc 8000049 15999019)
    (he : ∀ d : ℕ, 0 < d → R F d = R Y d)
    (hl : 8000049 ∈ Y) (hr : 15999019 ∈ Y) (hz : 8011671 ∈ Y)
    (h1 : 15987217 ∈ Y) (h2 : 15982813 ∈ Y) (h3 : 15980839 ∈ Y) : Y ⊆ envelope := by
  intro u hu
  apply in_frame (mem_Icc.mp (hb hu)).1
  rw [← gates.2.2.2.2, six, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
    three_bit hf hb he hl hr hz hu, near_bit hf hb he hu h1, near_bit hf hb he hu h2,
    near_bit hf hb he hu h3] <;> rfl

end GW5

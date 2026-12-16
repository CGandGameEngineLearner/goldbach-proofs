module

public import EHP.PolynomialSignMesh

@[expose] public section
noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal

namespace EHP

/-- Every selected interval touches a positive sample at one of its ends.
An interval with a nonpositive interior point then contains a zero in its
interior. Using open interiors prevents double counting zeros at grid points. -/
private theorem positive_endpoint_cells (F : ℝ → ℝ) (hc : Continuous F) (a w : ℝ)
    (hw : 0<w) (m : ℕ) (t : Finset ℕ) (ht : t ⊆ Finset.range m) (Z : Finset ℝ)
    (hz : ∀ x ∈ Ioo a (a+(m:ℝ)*w), F x=0 → x∈Z)
    (hp : ∀ k∈t, 0<F (a+(k:ℝ)*w) ∨ 0<F (a+(k:ℝ)*w+w)) :
    ENNReal.ofReal (((t.card-Z.card:ℕ):ℝ)*w) ≤
      volume ({x : ℝ | 0<F x} ∩ Ioo a (a+(m:ℝ)*w)) := by
  classical
  let left (k : ℕ) := a+(k:ℝ)*w
  let cell (k : ℕ) := Ioo (left k) (left k+w)
  have sep {k j : ℕ} (hk : k<j) : left k+w ≤ left j := by
    have h : (k:ℝ)+1≤j := by exact_mod_cast hk
    dsimp [left]
    linarith only [mul_le_mul_of_nonneg_right h hw.le]
  have disjoint {k j : ℕ} (h : k≠j) : Disjoint (cell k) (cell j) := by
    apply Set.disjoint_left.mpr
    intro x hk hj
    rcases lt_or_gt_of_ne h with he | he
    · exact (hk.2.trans_le (sep he)).not_ge hj.1.le
    · exact (hj.2.trans_le (sep he)).not_ge hk.1.le
  have hsub {k : ℕ} (hk : k∈t) : cell k ⊆ Ioo a (a+(m:ℝ)*w) := by
    intro x hx
    have hl : a≤left k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hw.le)
    exact ⟨hl.trans_lt hx.1,hx.2.trans_le (sep (Finset.mem_range.mp (ht hk)))⟩
  let good := t.filter fun k => ∀ x∈cell k, 0<F x
  let bad := t \ good
  have hg : good ⊆ t := Finset.filter_subset _ _
  have find_zero {k : ℕ} (hk : k∈bad) : ∃ z∈cell k, z∈Z := by
    obtain ⟨hkt,hkg⟩ := Finset.mem_sdiff.mp hk
    have hbad : ¬∀ x∈cell k, 0<F x := fun h => hkg (Finset.mem_filter.mpr ⟨hkt,h⟩)
    push Not at hbad
    obtain ⟨x,hx,hx'⟩ := hbad
    obtain hpos | hpos := hp k hkt
    · obtain ⟨z,hz',hz0⟩ := intermediate_value_Icc' hx.1.le hc.continuousOn
        (show 0∈Icc (F x) (F (left k)) from ⟨hx',hpos.le⟩)
      have hl : left k<z := lt_of_le_of_ne hz'.1 (by
        rintro he; exact hpos.ne' (by change F (left k)=0; rw [he,hz0]))
      have hi : z∈cell k := ⟨hl,hz'.2.trans_lt hx.2⟩
      exact ⟨z,hi,hz z (hsub hkt hi) hz0⟩
    · obtain ⟨z,hz',hz0⟩ := intermediate_value_Icc hx.2.le hc.continuousOn
        (show 0∈Icc (F x) (F (left k+w)) from ⟨hx',hpos.le⟩)
      have hr : z<left k+w := lt_of_le_of_ne hz'.2 (by
        rintro he; exact hpos.ne' (by change F (left k+w)=0; rw [←he,hz0]))
      have hi : z∈cell k := ⟨hx.1.trans_le hz'.1,hr⟩
      exact ⟨z,hi,hz z (hsub hkt hi) hz0⟩
  let pick (k : ℕ) := if hk : k∈bad then (find_zero hk).choose else 0
  have hpick {k : ℕ} (hk : k∈bad) : pick k∈cell k ∧ pick k∈Z := by
    simpa only [pick,dite_eq_left hk] using (find_zero hk).choose_spec
  have hb : bad.card ≤ Z.card := Finset.card_le_card_of_injOn pick
    (fun _ hk => (hpick hk).2) (by
      intro k hk j hj he
      by_contra hn
      exact Set.disjoint_left.mp (disjoint hn) (hpick hk).1 (he ▸ (hpick hj).1))
  have hcard := Finset.card_sdiff_add_card_eq_card hg
  change bad.card+good.card=t.card at hcard
  have hmu : volume (⋃ k∈good, cell k) = ENNReal.ofReal ((good.card:ℝ)*w) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h => disjoint h) (fun _ _ => measurableSet_Ioo)]
    simp only [cell,Real.volume_Ioo,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  calc
    _ ≤ ENNReal.ofReal ((good.card:ℝ)*w) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.card-Z.card≤good.card by omega)) hw.le)
    _ = _ := hmu.symm
    _ ≤ _ := measure_mono (by
      intro x hx
      obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨(Finset.mem_filter.mp hk).2 x hx,hsub (hg hk) hx⟩)

/-- The full cells have width 2w. Each zero can cost only one half-cell of
width w, even if it lies at the common boundary of two cells. -/
theorem midpoint_positive_samples_measure (F : ℝ → ℝ) (hc : Continuous F)
    (a w : ℝ) (hw : 0<w) (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (Z : Finset ℝ) (hz : ∀ x ∈ Ioo a (a+(2*(m:ℝ))*w), F x=0 → x∈Z)
    (hp : ∀ k∈s, 0<F (a+(2*(k:ℝ)+1)*w)) :
    ENNReal.ofReal (((2*s.card-Z.card:ℕ):ℝ)*w) ≤
      volume ({x : ℝ | 0<F x} ∩ Ioo a (a+(2*(m:ℝ))*w)) := by
  classical
  let pairs := s ×ˢ Finset.range 2
  let index (p : ℕ×ℕ) := 2*p.1+p.2
  let cells := pairs.image index
  have hc' : cells.card=2*s.card := by
    have inj : Set.InjOn index (pairs:Set (ℕ×ℕ)) := by
      rintro ⟨i,b⟩ hi ⟨j,c⟩ hj eq
      have hb := Finset.mem_range.mp (Finset.mem_product.mp hi).2
      have hd := Finset.mem_range.mp (Finset.mem_product.mp hj).2
      dsimp [index] at eq
      exact Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)
    rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_range,Nat.mul_comm]
  have hh : cells ⊆ Finset.range (2*m) := by
    intro k hk
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hk
    have h₁ := Finset.mem_range.mp (hs (Finset.mem_product.mp hi).1)
    have h₂ := Finset.mem_range.mp (Finset.mem_product.mp hi).2
    apply Finset.mem_range.mpr
    dsimp [index]; dsimp at h₁ h₂; omega
  have mark : ∀ k∈cells, 0<F (a+(k:ℝ)*w) ∨ 0<F (a+(k:ℝ)*w+w) := by
    intro k hk
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hk
    have hpos := hp i (Finset.mem_product.mp hi).1
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hi).2
    dsimp at hb
    have hb' : b=0 ∨ b=1 := by omega
    rcases hb' with rfl | rfl
    · right
      convert hpos using 2
      push_cast [index]
      ring
    · left
      simpa [index] using hpos
  have result := positive_endpoint_cells F hc a w hw (2*m) cells hh Z
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hz) mark
  simpa only [hc',Nat.cast_mul,Nat.cast_ofNat] using result

/-- The midpoint quadrature in additive form. It remains valid when the
function vanishes identically, in which case the sample set is empty. -/
theorem midpoint_count_le_measure_add (F : ℝ → ℝ) (hc : Continuous F)
    (a w : ℝ) (hw : 0<w) (m d : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (zeros : (∀ x, F x=0) ∨ ∃ Z : Finset ℝ, Z.card≤d ∧
      ∀ x ∈ Ioo a (a+2*(m:ℝ)*w), F x=0 → x∈Z)
    (hp : ∀ k∈s, 0<F (a+(2*(k:ℝ)+1)*w)) :
    (2*ENNReal.ofReal w)*(s.card:ℝ≥0∞) ≤
      volume ({x : ℝ | 0<F x} ∩ Ioo a (a+2*(m:ℝ)*w)) + d*ENNReal.ofReal w := by
  classical
  rcases zeros with zero | ⟨Z,hd,hz⟩
  · have he : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have h := hp k hk; rw [zero] at h; exact h.false)
    simp [he]
  have hh := midpoint_positive_samples_measure F hc a w hw m s hs Z hz hp
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at hh
  have hN : 2*s.card ≤ (2*s.card-Z.card)+d := by omega
  calc
    _ = ((2*s.card:ℕ):ℝ≥0∞)*ENNReal.ofReal w := by push_cast; ring
    _ ≤ (((2*s.card-Z.card)+d:ℕ):ℝ≥0∞)*ENNReal.ofReal w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) bot_le
    _ = ((2*s.card-Z.card:ℕ):ℝ≥0∞)*ENNReal.ofReal w + d*ENNReal.ofReal w := by
      rw [Nat.cast_add,add_mul]
    _ ≤ _ := add_le_add hh le_rfl

end EHP

import Conjectures.TriangleLogSaving.Dc06.Proto

open Finset
open scoped Classical
noncomputable section
namespace Spill

private theorem tri (a d : ℕ) :
    d^2 ≤ 2 * (∑ n ∈ Ico (a+1) d, n) + a^2 + a + d := by
  have hs (s : ℕ) : 2 * (∑ n ∈ range s, n) + s = s^2 := by
    induction s with
    | zero => simp
    | succ s ih => rw [sum_range_succ]; nlinarith
  by_cases h : a+1 ≤ d
  · have hh := hs d
    rw [← sum_range_add_sum_Ico _ h] at hh
    nlinarith [hs (a+1)]
  · have h' : d ≤ a := by omega
    have := Nat.pow_le_pow_left h' 2
    omega

private theorem bounds (b m i : ℕ) (hb : 0 < b) (hi : i ≤ b) :
    let a := Nat.sqrt (i*m^2/b)
    b*a^2 ≤ i*m^2 ∧ i*m^2 < b*(a+1)^2 ∧ a ≤ m := by
  intro a
  have h1 : b*a^2 ≤ i*m^2 := by
    rw [mul_comm b]
    exact (Nat.le_div_iff_mul_le hb).mp (Nat.sqrt_le' _)
  have h2 : i*m^2 < b*(a+1)^2 := by
    rw [mul_comm b]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' _)
  refine ⟨h1, h2, ?_⟩
  have hh := Nat.le_of_mul_le_mul_left (h1.trans (Nat.mul_le_mul_right _ hi)) hb
  nlinarith

private theorem cells {b m i : ℕ} (hb : 1 ≤ b) (hm : 2 ≤ m) (hi : i < b) :
    ∃ T : Finset (ℕ × ℕ), (∀ t ∈ T, valid b m i t) ∧
      m^2 ≤ 2*b*T.card + 24*b*m := by
  let a := Nat.sqrt (i*m^2/b)
  let z := Nat.sqrt ((i+1)*m^2/b)
  let d := z-3
  obtain ⟨ha, ha', ham⟩ := bounds b m i hb hi.le
  obtain ⟨hz, hz', hzm⟩ := bounds b m (i+1) hb hi
  change b*a^2 ≤ _ at ha
  change _ < b*(a+1)^2 at ha'
  change a ≤ m at ham
  change b*z^2 ≤ _ at hz
  change _ < b*(z+1)^2 at hz'
  change z ≤ m at hzm
  let f : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ := ⟨fun t => (t.1,t.2), by
    rintro ⟨n,k⟩ ⟨n',k'⟩ h
    simp_all only [Prod.mk.injEq]⟩
  refine ⟨((Ico (a+1) d).sigma fun n => range n).map f, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨n,k⟩, hn, rfl⟩ := mem_map.mp ht
    simp only [mem_sigma, mem_Ico, mem_range] at hn
    change 1 ≤ n ∧ n+4 ≤ m ∧ k < n ∧ i*m^2 ≤ b*n^2 ∧ b*(n+3)^2 < (i+1)*m^2
    have hnz : n+3 < z := by omega
    refine ⟨by omega, by omega, hn.2, ha'.le.trans ?_, lt_of_lt_of_le ?_ hz⟩
    · exact Nat.mul_le_mul_left b (Nat.pow_le_pow_left hn.1.1 2)
    · exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hb
  · simp only [card_map, card_sigma, card_range]
    have hdz : z+1 ≤ d+4 := by omega
    have h1 : (z+1)^2 ≤ 2 * (∑ n ∈ Ico (a+1) d, n) + a^2 + 24*m := by
      have hdm : d ≤ m := by omega
      nlinarith [Nat.pow_le_pow_left hdz 2, tri a d]
    nlinarith only [Nat.mul_le_mul_left b h1, ha, hz']

private theorem assign {b m C q : ℕ} (hb : 1 ≤ b) (hm : 2 ≤ m)
    (hq : 2*b*q + 24*b*m ≤ m^2)
    (x : ℕ → ℕ) (hx : ∀ c < C, x c < b)
    (hs : ∀ i < b, ((range C).filter fun c => x c = i).card = q) :
    ∃ L : ℕ → ℕ × ℕ, (∀ c < C, x c < b ∧ valid b m (x c) (L c)) ∧
      ∀ c < C, ∀ t < C, L c = L t → c = t := by
  have aux (i : ℕ) : ∃ f : ℕ → ℕ × ℕ, i < b →
      (∀ c < C, x c = i → valid b m i (f c)) ∧
      ∀ c < C, x c = i → ∀ t < C, x t = i → f c = f t → c = t := by
    by_cases hi : i < b
    · obtain ⟨T,hT,ht⟩ := cells hb hm hi
      let S := (range C).filter fun c => x c = i
      have hd : Fintype.card ↥S ≤ T.card := by
        rw [Fintype.card_coe, show S.card = q from hs i hi]
        exact Nat.le_of_mul_le_mul_left (show 2*b*q ≤ 2*b*T.card by omega) (by positivity)
      obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset hd
      have mem (c : ℕ) (hc : c < C) (e : x c = i) : c ∈ S :=
        mem_filter.mpr ⟨mem_range.mpr hc,e⟩
      refine ⟨fun c => if h : c ∈ S then f ⟨c,h⟩ else (0,0), fun _ => ⟨?_,?_⟩⟩
      · intro c hc e
        simp only [dite_eq_left (mem c hc e)]
        exact hT _ (hf ⟨_,rfl⟩)
      · intro c hc ec t ht et he
        simp only [dite_eq_left (mem c hc ec), dite_eq_left (mem t ht et)] at he
        exact congrArg Subtype.val (f.injective he)
    · exact ⟨fun _ => (0,0), fun h => (hi h).elim⟩
  choose f hf using aux
  let L := fun c => f (x c) c
  have hv (c : ℕ) (hc : c < C) : valid b m (x c) (L c) :=
    (hf _ (hx c hc)).1 c hc rfl
  have mono (c : ℕ) (hc : c < C) (t : ℕ) (ht : t < C) (he : L c = L t) : x c ≤ x t := by
    have h1 := (hv c hc).2.2.2.1
    rw [he] at h1
    have h2 := (hv t ht).2.2.2.2
    by_contra! h
    have h3 := Nat.mul_le_mul_right (m^2) h
    have h4 : b*(L t).1^2 ≤ b*((L t).1+3)^2 := by gcongr; omega
    exact h2.not_ge (h3.trans (h1.trans h4))
  refine ⟨L, fun c hc => ⟨hx c hc,hv c hc⟩, ?_⟩
  intro c hc t ht he
  have eq := le_antisymm (mono c hc t ht he) (mono t ht c hc he.symm)
  apply (hf _ (hx t ht)).2 c hc eq t ht rfl
  unfold L at he
  rwa [eq] at he

private theorem label {b r J C : ℕ} (M : ℕ → ℕ → ℕ)
    (h : ∀ i < b, (∑ j ∈ range b, M i j) = r)
    (hC : C = (b*r)*J) :
    ∃ x y : ℕ → ℕ, (∀ c < C, x c < b ∧ y c < b) ∧
      ∀ i < b, ∀ j < b, ((range C).filter fun c => x c = i ∧ y c = j).card = J*M i j := by
  let S := ((range b) ×ˢ (range b)).sigma fun p => range (J*M p.1 p.2)
  have hs : Fintype.card ↥S = C := by
    rw [Fintype.card_coe, card_sigma, sum_product]
    simp only [card_range, ← mul_sum]
    rw [sum_congr rfl (fun i hi => h i (mem_range.mp hi)), sum_const, card_range,
      smul_eq_mul, hC]
    ring
  let e : Fin C ≃ ↥S := (Fintype.equivFinOfCardEq hs).symm
  let w : ℕ → Σ _ : ℕ × ℕ, ℕ := fun c => if hc : c < C then (e ⟨c,hc⟩).val else ⟨(0,0),0⟩
  have hw (c : ℕ) (hc : c < C) : w c ∈ S := by
    simp only [w, dite_eq_left hc]
    exact (e ⟨c,hc⟩).property
  refine ⟨fun c => (w c).1.1, fun c => (w c).1.2, ?_, ?_⟩
  · intro c hc
    simpa using (mem_sigma.mp (hw c hc)).1
  intro i hi j hj
  rw [← card_range (J*M i j)]
  apply card_bij (fun c _ => (w c).2)
  · intro c hc
    obtain ⟨hc,h1,h2⟩ := mem_filter.mp hc
    simpa only [h1,h2] using (mem_sigma.mp (hw c (mem_range.mp hc))).2
  · intro c hc t ht eq
    obtain ⟨hc,h1,h2⟩ := mem_filter.mp hc
    obtain ⟨ht,h3,h4⟩ := mem_filter.mp ht
    have he : w c = w t := Sigma.ext (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
      (heq_of_eq eq)
    simp only [w, dite_eq_left (mem_range.mp hc), dite_eq_left (mem_range.mp ht)] at he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  · intro k hk
    have hh : (⟨(i,j),k⟩ : Σ _ : ℕ × ℕ, ℕ) ∈ S :=
      mem_sigma.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,hk⟩
    obtain ⟨c,hc⟩ := e.surjective ⟨_,hh⟩
    have he : w c.val = ⟨(i,j),k⟩ := by simp [w, c.isLt, hc]
    exact ⟨c.val, mem_filter.mpr ⟨mem_range.mpr c.isLt, by simp [he]⟩, by simp [he]⟩

private theorem loads {C b q : ℕ} (x y : ℕ → ℕ) (hy : ∀ c < C, y c < b)
    (i : ℕ) (h : (∑ j ∈ range b,
      ((range C).filter fun c => x c = i ∧ y c = j).card) = q) :
    ((range C).filter fun c => x c = i).card = q := by
  have ht : (↑((range C).filter fun c => x c = i) : Set ℕ).MapsTo y (range b) := by
    intro c hc
    exact mem_range.mpr (hy c (mem_range.mp (mem_filter.mp hc).1))
  rw [card_eq_sum_card_fiberwise ht]
  simpa only [filter_filter] using h

theorem schedule (b r m : ℕ) (hb : 1 ≤ b) (hr : 1 ≤ r) (hm : 1000*b*r ≤ m)
    (M : ℕ → ℕ → ℕ)
    (h : ∀ i < b, (∑ j ∈ Finset.range b, M i j) = r ∧ (∑ j ∈ Finset.range b, M j i) = r) :
    ∃ C J : ℕ, ∃ L R : ℕ → ℕ × ℕ, ∃ x y : ℕ → ℕ, Plan b r m C J M L R x y := by
  let J := (m^2-24*b*m)/(2*b*r)
  let C := (b*r)*J
  have hbr : b ≤ b*r := by simpa using Nat.mul_le_mul_left b hr
  have hm' : 1000*(b*r) ≤ m := by rwa [mul_assoc] at hm
  have hm2 : 2 ≤ m := by omega
  have hbig : 2*b*r + 24*b*m ≤ m^2 := by
    nlinarith only [Nat.mul_le_mul_right m hm', Nat.mul_le_mul_right m hbr,
      Nat.mul_le_mul_left (b*r) hm2]
  have hp : 0 < 2*b*r := by positivity
  have hj : 1 ≤ J := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hu : 2*b*(J*r) + 24*b*m ≤ m^2 := by
    have ht : J*(2*b*r) ≤ m^2-24*b*m := (Nat.le_div_iff_mul_le hp).mp (le_refl J)
    rw [show 2*b*(J*r) = J*(2*b*r) by ring]
    omega
  have hfull : m^2 ≤ 2*C + 50*b*r*m := by
    have ht : m^2-24*b*m < (J+1)*(2*b*r) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self J)
    have ht' : m^2 ≤ (J+1)*(2*b*r) + 24*b*m := by omega
    unfold C
    nlinarith only [ht', Nat.mul_le_mul_right m hbr, Nat.mul_le_mul_left (b*r) hm2]
  obtain ⟨x,y,hxy,he⟩ := label M (fun i hi => (h i hi).1) (show C = (b*r)*J from rfl)
  have hx := fun c hc => (hxy c hc).1
  have hy := fun c hc => (hxy c hc).2
  have row (i : ℕ) (hi : i < b) : ((range C).filter fun c => x c = i).card = J*r := by
    apply loads x y hy
    rw [sum_congr rfl (fun j hj => he i hi j (mem_range.mp hj)), ← mul_sum, (h i hi).1]
  have col (i : ℕ) (hi : i < b) : ((range C).filter fun c => y c = i).card = J*r := by
    apply loads y x hx
    rw [← (h i hi).2, mul_sum]
    apply sum_congr rfl
    intro j hj
    simpa only [and_comm] using he j (mem_range.mp hj) i hi
  obtain ⟨L,hL,il⟩ := assign hb hm2 hu x hx row
  obtain ⟨R,hR,ir⟩ := assign hb hm2 hu y hy col
  refine ⟨C,J,L,R,x,y,hb,hr,rfl,?_,hfull,hj,hL,hR,il,ir,he⟩
  unfold C
  nlinarith only [hu, Nat.zero_le (24*b*m)]

end Spill

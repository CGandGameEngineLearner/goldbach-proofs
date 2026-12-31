import Conjectures.TriangleLogSaving.Gc06.Axis

open Finset
open scoped Classical
noncomputable section
namespace TileC

private lemma pushSub {I : Type} [Fintype I] (s a b : I → ℤ) :
    enc s (a-b) = enc s a - enc s b := by
  simp [enc, sub_mul, sum_sub_distrib]

private lemma pushLabel {I : Type} [Fintype I] (s : I → ℤ) (X : Finset ℤ)
    (r : ℕ) (hs : Free s (r*2^X.card)) :
    ∃ l : ℤ → I → ℤ, ∀ x ∈ X, ∀ y ∈ X, ∀ c : I → ℤ,
      (∀ j, |c j| ≤ (r : ℤ)) → y = x + enc s c → l y = l x + c := by
  induction X using Finset.induction_on generalizing r with
  | empty => exact ⟨0, by simp⟩
  | @insert a X ha ih =>
    rw [card_insert_of_notMem ha, pow_succ, ← mul_assoc, mul_right_comm] at hs
    obtain ⟨l,hl⟩ := ih (r*2) hs
    have step : ∃ b : I → ℤ, ∀ y ∈ X, ∀ c : I → ℤ,
        (∀ j, |c j| ≤ (r : ℤ)) → y = a + enc s c → l y = b + c := by
      by_cases he : ∃ z ∈ X, ∃ d : I → ℤ, (∀ j, |d j| ≤ (r : ℤ)) ∧ z = a + enc s d
      · obtain ⟨z,hz,d,hd,he⟩ := he
        refine ⟨l z - d, ?_⟩
        intro y hy c hc e
        rw [hl z hz y hy (c-d) (by
          intro j
          simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat]
          rw [mul_two]
          exact (abs_sub _ _).trans (add_le_add (hc j) (hd j))) (by rw [pushSub]; omega)]
        abel
      · exact ⟨0, fun y hy c hc e => (he ⟨y,hy,c,hc,e⟩).elim⟩
    obtain ⟨b,hb⟩ := step
    let L := fun x => if x = a then b else l x
    have old (x) (hx : x ∈ X) : L x = l x := ite_eq_right (ne_of_mem_of_not_mem hx ha)
    have fresh : L a = b := ite_eq_left rfl
    refine ⟨L, ?_⟩
    intro x hx y hy c hc e
    rcases mem_insert.mp hx with rfl | hx₁ <;> rcases mem_insert.mp hy with rfl | hy₁
    · have hc0 : c = 0 := funext (hs c (fun j => (hc j).trans (by
        exact_mod_cast (show r ≤ r*2*2^X.card from
          (Nat.le_mul_of_pos_right r (show 0 < 2 by decide)).trans
            (Nat.le_mul_of_pos_right _ (by positivity))))) (by omega))
      rw [hc0, add_zero]
    · rw [fresh, old _ hy₁, hb _ hy₁ c hc e]
    · have h := hb x hx₁ (-c) (by simpa using hc) (by
        have hn : enc s (-c) = -enc s c := by simp [enc, neg_mul, sum_neg_distrib]
        rw [hn]
        omega)
      rw [fresh, old _ hx₁, h]
      abel
    · rw [old _ hx₁, old _ hy₁, hl _ hx₁ _ hy₁ c (fun j => (hc j).trans (by push_cast; omega)) e]

private lemma pushSmall {k : ℕ} {i : Fin 4} {d : Ix k → ℤ} (hd : d ∈ shape k i)
    (j : Ix k) : |d j| ≤ 1 := by
  obtain ⟨ε, -, rfl⟩ := mem_image.mp hd
  unfold digit
  split_ifs <;> norm_num

theorem push {k : ℕ} (s : Ix k → ℤ) (hs : Free s (distBound k))
    (g : Fin 4 → (ℤ →₀ ℝ)) (hc : ∑ i, (g i).support.card < 3*2^k)
    (he : ∀ f : ℤ → ℝ, ∑ i, ∑ x ∈ (g i).support, ∑ d ∈ shape k i, g i x * f (x+enc s d) = 0) :
    ∃ (U : Fin 4 → Finset (Vec k)) (h : Fin 4 → Vec k → ℝ),
      kills U h ∧ (∀ i, ∀ x ∈ U i, h i x ≠ 0) ∧ ∀ i, (U i).card = (g i).support.card := by
  let X := univ.biUnion fun i => (g i).support
  have hX (i) (x) (hx : x ∈ (g i).support) : x ∈ X :=
    mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hcard : X.card ≤ 3*2^k := card_biUnion_le.trans hc.le
  have hr : 2*2^X.card ≤ distBound k :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) hcard)
  obtain ⟨l,hl⟩ := pushLabel s X 2 (fun d hd => hs d
    (fun j => (hd j).trans (Int.ofNat_le.mpr hr)))
  let liftX : ℤ → Vec k := fun x => (x - enc s (l x), l x)
  let readX : Vec k → ℤ := fun v => v.1 + enc s v.2
  have back : Function.LeftInverse readX liftX := fun x => sub_add_cancel x _
  have agree (z : ℤ) : ∃ v : Vec k, ∀ x ∈ X, ∀ d : Ix k → ℤ,
      (∀ j, |d j| ≤ 1) → x + enc s d = z → v = liftX x + (0,d) := by
    by_cases hex : ∃ y ∈ X, ∃ e : Ix k → ℤ, (∀ j, |e j| ≤ 1) ∧ y + enc s e = z
    · obtain ⟨y,hy,e,he',hyz⟩ := hex
      refine ⟨liftX y + (0,e), ?_⟩
      intro x hx d hd hxz
      have hxy := hl x hx y hy (d-e) (fun j => by
        rw [Pi.sub_apply]
        exact (abs_sub _ _).trans ((add_le_add (hd j) (he' j)).trans (by decide)))
        (by rw [pushSub]; omega)
      apply Prod.ext
      · change y - enc s (l y) + 0 = x - enc s (l x) + 0
        have ha : enc s (l x + (d-e)) = enc s (l x) + enc s (d-e) := by
          simp [enc, add_mul, sum_add_distrib]
        rw [hxy, ha, pushSub]
        omega
      · change l y + e = l x + d
        rw [hxy]
        abel
    · exact ⟨0, fun x hx d hd hz => (hex ⟨x,hx,d,hd,hz⟩).elim⟩
  choose v hv using agree
  refine ⟨fun i => (g i).support.image liftX, fun i w => g i (readX w), ?_, ?_, ?_⟩
  · intro f
    refine Eq.trans ?_ (he fun z => f (v z))
    refine sum_congr rfl fun i _ => ?_
    rw [sum_image back.injective.injOn]
    refine sum_congr rfl fun x hx => sum_congr rfl fun d hd => ?_
    change g i (readX (liftX x)) * f (liftX x + (0,d)) = _
    rw [back x, hv _ x (hX i x hx) d (pushSmall hd) rfl]
  · intro i w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    change g i (readX (liftX x)) ≠ 0
    rw [back x]
    exact Finsupp.mem_support_iff.mp hx
  · exact fun _ => card_image_of_injective _ back.injective

end TileC

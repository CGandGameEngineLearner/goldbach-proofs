import Mathlib
private theorem myFarkasStep {X : Type} (E : Finset X) (a b : X → ℝ)
    (hz : ∀ x ∈ E, a x = 0 → b x ≤ 0)
    (hp : ∀ x ∈ E, 0 < a x → ∀ y ∈ E, a y < 0 → a x * b y - a y * b x ≤ 0) :
    ∃ r : ℝ, ∀ x ∈ E, b x ≤ r * a x := by
  classical
  let P := E.filter fun x => 0 < a x
  let N := E.filter fun x => a x < 0
  let f := fun x => b x / a x
  by_cases hP : P.Nonempty
  · obtain ⟨x, hx, hmax⟩ := P.exists_max_image f hP
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    refine ⟨f x, fun y hy => ?_⟩
    rcases lt_trichotomy (a y) 0 with h | h | h
    · unfold f
      rw [div_mul_eq_mul_div, le_div_iff₀ hx']
      linarith only [hp x hx hx' y hy h]
    · rw [h, mul_zero]
      exact hz y hy h
    · exact (div_le_iff₀ h).mp (hmax _ (Finset.mem_filter.mpr ⟨hy,h⟩))
  · have hneg (x : X) (hx : x ∈ E) : a x ≤ 0 :=
      le_of_not_gt fun h => hP ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
    by_cases hN : N.Nonempty
    · obtain ⟨x, _, hmin⟩ := N.exists_min_image f hN
      refine ⟨f x, fun y hy => ?_⟩
      rcases (hneg y hy).eq_or_lt with h | h
      · rw [h, mul_zero]
        exact hz y hy h
      · exact (le_div_iff_of_neg h).mp (hmin _ (Finset.mem_filter.mpr ⟨hy,h⟩))
    · refine ⟨0, fun y hy => ?_⟩
      rw [zero_mul]
      exact hz y hy ((hneg y hy).eq_of_not_lt fun h => hN ⟨y, Finset.mem_filter.mpr ⟨hy,h⟩⟩)

private theorem myFarkas {X : Type} (E : Finset X) (J : Finset ℕ)
    (M : ℕ → X → ℝ) (c : X → ℝ)
    (h : ∀ w : X → ℝ, (∀ x ∈ E, 0 ≤ w x) →
      (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) → ∑ x ∈ E, c x * w x ≤ 0) :
    ∃ y : ℕ → ℝ, ∀ x ∈ E, c x ≤ ∑ d ∈ J, y d * M d x := by
  classical
  induction J using Finset.induction_on generalizing X with
  | empty =>
    refine ⟨0, fun x hx => ?_⟩
    have hh := h (fun z => if z = x then 1 else 0) (by intros; split <;> simp) (by simp)
    simpa [hx] using hh
  | @insert d J hd ih =>
    let a := M d
    let e (x : X) : X → ℝ := fun z => if z = x then 1 else 0
    let p (z : X × X) := fun t => a z.1 * e z.2 t - a z.2 * e z.1 t
    let L (r w : X → ℝ) := ∑ x ∈ E, r x * w x
    let S := ((E.image e) ∪ ((E ×ˢ E).image p)).filter fun w =>
      (∀ x ∈ E, 0 ≤ w x) ∧ L a w = 0
    have hL (r : X → ℝ) (t : (X → ℝ) → ℝ) :
        L r (fun x => ∑ w ∈ S, t w * w x) = ∑ w ∈ S, L r w * t w := by
      simp only [L, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by ring
    have hS : ∀ t : (X → ℝ) → ℝ, (∀ w ∈ S, 0 ≤ t w) →
        (∀ i ∈ J, ∑ w ∈ S, L (M i) w * t w = 0) → ∑ w ∈ S, L c w * t w ≤ 0 := by
      intro t ht hm
      rw [← hL]
      apply h
      · exact fun x hx => Finset.sum_nonneg fun w hw =>
          mul_nonneg (ht w hw) ((Finset.mem_filter.mp hw).2.1 x hx)
      · intro i hi
        rw [show (∑ x ∈ E, M i x * ∑ w ∈ S, t w * w x) =
          ∑ w ∈ S, L (M i) w * t w from hL _ _]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.sum_eq_zero fun w hw => by
            rw [show L (M i) w = 0 from (Finset.mem_filter.mp hw).2.2, zero_mul]
        · exact hm i hi
    obtain ⟨y, hy⟩ := ih S (fun i => L (M i)) (L c) hS
    let b := fun x => c x - ∑ i ∈ J, y i * M i x
    have haux (w : X → ℝ) (hw : w ∈ S) : L b w ≤ 0 := by
      have hh : L b w = L c w - ∑ i ∈ J, y i * L (M i) w := by
        simp only [L, b, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm (s := E) (t := J)]
      rw [hh]
      exact sub_nonpos.mpr (hy _ hw)
    have he (r : X → ℝ) (x : X) (hx : x ∈ E) : L r (e x) = r x := by
      simp [L, e, hx]
    have hp (r : X → ℝ) (x : X) (hx : x ∈ E) (z : X) (hz : z ∈ E) :
        L r (p (x,z)) = a x * r z - a z * r x := by
      have hh : L r (p (x,z)) = a x * L r (e z) - a z * L r (e x) := by
        simp only [L, p, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun v _ => by ring
      rw [hh, he _ _ hx, he _ _ hz]
    have hen (x z : X) : 0 ≤ e x z := by unfold e; split <;> simp
    have hz (x : X) (hx : x ∈ E) (ha : a x = 0) : b x ≤ 0 := by
      rw [← he b x hx]
      apply haux
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),
        fun z _ => hen x z, (he a x hx).trans ha⟩
    have hp' (x : X) (hx : x ∈ E) (ha : 0 < a x) (z : X) (hz : z ∈ E) (ha' : a z < 0) :
        a x * b z - a z * b x ≤ 0 := by
      rw [← hp b x hx z hz]
      apply haux
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem p (Finset.mem_product.mpr ⟨hx,hz⟩)), ?_, ?_⟩
      · intro t _
        exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ha'.le (hen x t)).trans
          (mul_nonneg ha.le (hen z t)))
      · rw [hp a x hx z hz, mul_comm, sub_self]
    obtain ⟨r, hr⟩ := myFarkasStep E a b hz hp'
    refine ⟨fun i => if i = d then r else y i, fun x hx => ?_⟩
    simp only [Finset.sum_insert hd, ↓reduceIte]
    have hh := hr x hx
    unfold b a at hh
    refine (sub_le_iff_le_add.mp hh).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [show i ≠ d from fun h' => hd (h' ▸ hi)]

private theorem glDual (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    let valid := fun w : ℕ → ℝ =>
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = b d)
    (∃ w, valid w) → ∀ c : ℕ → ℝ, ∀ t : ℝ,
    (∀ w, valid w → ∑ x ∈ E, c x * w x ≤ t) ↔
      ∃ y : ℕ → ℝ, (∑ d ∈ J, y d * b d) +
        (∑ x ∈ E, max 0 (c x - ∑ d ∈ J, y d * M d x)) ≤ t := by
  classical
  intro valid _ c t
  have split (u y : ℕ → ℝ) :
      ∑ x ∈ E, (c x - ∑ d ∈ J, y d * M d x) * u x =
      (∑ x ∈ E, c x * u x) - ∑ d ∈ J, y d * ∑ x ∈ E, M d x * u x := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm (s := E) (t := J)]
  constructor
  · intro h
    let I (W : Finset ℕ) (x : ℕ) : ℝ := if x ∈ W then 1 else 0
    let R (p : ℕ → ℝ) (q : ℝ) (W : Finset ℕ) := (∑ x ∈ E, p x * I W x) - q
    have ht (w : Finset ℕ → ℝ) (hw : ∀ W ∈ E.powerset, 0 ≤ w W)
        (he : ∀ d ∈ J, ∑ W ∈ E.powerset, R (M d) (b d) W * w W = 0) :
        ∑ W ∈ E.powerset, R c t W * w W ≤ 0 := by
      let A := ∑ W ∈ E.powerset, w W
      let u (x : ℕ) := ∑ W ∈ E.powerset, I W x * w W
      have hu (x : ℕ) : 0 ≤ u x ∧ u x ≤ A := by
        constructor
        · exact Finset.sum_nonneg fun W hW => mul_nonneg (by unfold I; split <;> norm_num) (hw W hW)
        · apply Finset.sum_le_sum
          intro W hW
          unfold I
          split <;> simp [hw W hW]
      have eq (p : ℕ → ℝ) (q : ℝ) :
          ∑ W ∈ E.powerset, R p q W * w W = (∑ x ∈ E, p x * u x) - q * A := by
        simp only [R,u,A,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm (s := E.powerset) (t := E)]
      rw [eq,sub_nonpos]
      have hA : 0 ≤ A := Finset.sum_nonneg hw
      rcases hA.eq_or_lt with hA|hA
      · have hz (x) : u x = 0 := le_antisymm ((hu x).2.trans_eq hA.symm) (hu x).1
        simp [hz,← hA]
      have hv : valid (fun x => u x / A) := by
        constructor
        · exact fun x _ => ⟨div_nonneg (hu x).1 hA.le,(div_le_one hA).mpr (hu x).2⟩
        · intro d hd
          have e := he d hd
          rw [eq,sub_eq_zero] at e
          simp only [← mul_div_assoc, ← Finset.sum_div, e,mul_div_cancel_right₀ _ hA.ne']
      have e := h _ hv
      simp only [← mul_div_assoc, ← Finset.sum_div] at e
      exact (div_le_iff₀ hA).mp e
    obtain ⟨y,hy⟩ := myFarkas E.powerset J (fun d => R (M d) (b d)) (R c t) ht
    let W := E.filter fun x => 0 ≤ c x - ∑ d ∈ J, y d * M d x
    have hh := hy W (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    simp only [R,mul_sub,Finset.sum_sub_distrib] at hh
    refine ⟨y,?_⟩
    have pos : (∑ x ∈ E, max 0 (c x - ∑ d ∈ J, y d * M d x)) =
        ∑ x ∈ E, (c x - ∑ d ∈ J, y d * M d x) * I W x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [I,W,Finset.mem_filter,hx,true_and]
      split
      · rename_i he; rw [max_eq_right he,mul_one]
      · rename_i he; rw [max_eq_left (le_of_not_ge he),mul_zero]
    rw [pos,split]
    linarith
  · rintro ⟨y,hy⟩ w hw
    have h' := split w y
    rw [Finset.sum_congr (s₁ := J) (s₂ := J) (g := fun d => y d * b d) rfl
      (fun d hd => congrArg (y d * ·) (hw.2 d hd))] at h'
    have le : (∑ x ∈ E, (c x - ∑ d ∈ J, y d * M d x) * w x) ≤
        ∑ x ∈ E, max 0 (c x - ∑ d ∈ J, y d * M d x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rcases le_total (c x - ∑ d ∈ J, y d * M d x) 0 with e|e
      · exact (mul_nonpos_of_nonpos_of_nonneg e (hw.1 x hx).1).trans (le_max_left _ _)
      · exact (mul_le_of_le_one_right e (hw.1 x hx).2).trans (le_max_right _ _)
    linarith

private theorem gjUnion (P W : Finset ℕ) (hd : Disjoint P W) (d : ℕ) (hpos : 0 < d) :
    let R := fun (V : Finset ℕ) => ((V.filter fun x => x+d ∈ V).card : ℝ)
    R (P ∪ W) = R P + R W + ∑ x ∈ W, ((P.filter fun p => Nat.dist p x = d).card : ℝ) := by
  classical
  intro R
  have hs (V : Finset ℕ) : R V = ∑ x ∈ V, if x+d ∈ V then (1:ℝ) else 0 := by
    simp [R]
  have hh (x : ℕ) :
      (if x+d ∈ P ∪ W then (1:ℝ) else 0) =
      (if x+d ∈ P then (1:ℝ) else 0) + (if x+d ∈ W then (1:ℝ) else 0) := by
    by_cases hp : x+d ∈ P
    · have hw : x+d ∉ W := fun h => Finset.disjoint_left.mp hd hp h
      simp [hp,hw]
    simp [hp]
  have he (x : ℕ) : ((P.filter fun p => Nat.dist p x = d).card : ℝ) =
      (∑ p ∈ P, if p+d = x then (1:ℝ) else 0) + (if x+d ∈ P then (1:ℝ) else 0) := by
    have eq (p : ℕ) : (if Nat.dist p x = d then (1:ℝ) else 0) =
        (if p+d = x then (1:ℝ) else 0) + (if x+d = p then (1:ℝ) else 0) := by
      unfold Nat.dist
      split_ifs <;> first | omega | norm_num
    rw [← Finset.sum_boole]
    simp only [eq, Finset.sum_add_distrib]
    simp
  have hcross : (∑ x ∈ W, ∑ p ∈ P, if p+d = x then (1:ℝ) else 0) =
      ∑ p ∈ P, if p+d ∈ W then (1:ℝ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => by simp)
  rw [hs,hs,hs,Finset.sum_union hd]
  simp only [hh,he,Finset.sum_add_distrib,hcross]
  ring

theorem Conjectures.TriangleLogSaving.Gj01 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
let R := fun (V : Finset ℕ) (d : ℕ) => (V.filter fun x => x+d ∈ V).card
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let b := fun d => (R Q d:ℝ) - R P d
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = b d)
let chi := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
(∀ W ⊆ E, valid (chi W) ↔ ∀ d ∈ J, R (P ∪ W) d = R (Q ∪ W) d) ∧
((∃ w, valid w) → ∀ c : ℕ → ℝ, ∀ t : ℝ,
  (∀ w, valid w → ∑ x ∈ E, c x * w x ≤ t) ↔
  ∃ y : ℕ → ℝ, (∑ d ∈ J, y d * b d) +
   (∑ x ∈ E, max 0 (c x - ∑ d ∈ J, y d * M d x)) ≤ t)) := by
  classical
  intro n P Q E _ _ hd _ _ R M J b valid chi
  refine ⟨?_,glDual E J M b⟩
  intro W hW
  have dp : Disjoint P W := hd.mono Finset.subset_union_left hW
  have dq : Disjoint Q W := hd.mono Finset.subset_union_right hW
  have hb : ∀ x ∈ E, 0 ≤ chi W x ∧ chi W x ≤ 1 := by
    intro x _
    simp only [chi]
    split <;> norm_num
  have he (d : ℕ) (hd : d ∈ J) :
      (∑ x ∈ E, M d x * chi W x) = b d ↔ R (P ∪ W) d = R (Q ∪ W) d := by
    have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
    have hs : (∑ x ∈ E, M d x * chi W x) = ∑ x ∈ W, M d x := by
      rw [← Finset.sum_subset hW (f := fun x => M d x * chi W x)
        (by intro x _ hx; simp [chi,hx])]
      exact Finset.sum_congr rfl (fun x hx => by simp [chi,hx])
    rw [hs]
    unfold M
    rw [Finset.sum_sub_distrib]
    have hp := gjUnion P W dp d hd'
    have hq := gjUnion Q W dq d hd'
    rw [← Nat.cast_inj (R := ℝ)]
    dsimp [b,R] at hp hq ⊢
    constructor <;> intro h <;> linarith
  exact ⟨fun h d hd => (he d hd).mp (h.2 d hd),fun h => ⟨hb,fun d hd => (he d hd).mpr (h d hd)⟩⟩
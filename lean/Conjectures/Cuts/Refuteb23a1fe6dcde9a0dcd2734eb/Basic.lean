import Mathlib

/- The bipartite minimum and its exact asymptotic criterion. -/

noncomputable section
open Filter Finset Asymptotics
open scoped Classical

namespace Cross661

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def lengths {X : Type*} [MetricSpace X] (A B : Finset X) : Finset ℝ :=
  (A ×ˢ B).image (fun p => dist p.1 p.2)

def count {X : Type*} [MetricSpace X] (A B : Finset X) : ℕ :=
  (lengths A B).card

def minimum (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧
    Disjoint A B ∧ count A B = k}

def bench (n : ℕ) : ℝ := (n : ℝ) / Real.sqrt (Real.log n)

def Small : Prop := (fun n : ℕ => (minimum n : ℝ)) =o[atTop] bench

section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {A B U V : Finset X} {r : ℝ}

theorem mem_lengths :
    r ∈ lengths A B ↔ ∃ a ∈ A, ∃ b ∈ B, dist a b = r := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,e⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hm).1,b,(mem_product.mp hm).2,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩

theorem comm (A B : Finset X) : count A B = count B A := by
  unfold count
  congr 1
  ext d
  simp only [mem_lengths]
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,dist_comm _ _⟩

theorem mono (ha : U ⊆ A) (hb : V ⊆ B) : count U V ≤ count A B :=
  card_le_card (image_mono _ (product_subset_product ha hb))

theorem positive (ha : A.Nonempty) (hb : B.Nonempty) : 0 < count A B := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact card_pos.mpr ⟨_,mem_lengths.mpr ⟨x,hx,y,hy,rfl⟩⟩

theorem image_scale [DecidableEq Y] {f : X → Y} {c : ℝ}
    (h : ∀ x y, dist (f x) (f y) = c * dist x y) (hc : c ≠ 0) (A B : Finset X) :
    count (A.image f) (B.image f) = count A B := by
  have e : lengths (A.image f) (B.image f) = (lengths A B).image (c * ·) := by
    ext d
    constructor
    · intro hd
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_lengths.mp hd
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,mem_lengths.mpr ⟨a,ha,b,hb,rfl⟩,(h a b).symm⟩
    · intro hd
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_lengths.mp hd'
      exact mem_lengths.mpr ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,h a b⟩
  unfold count
  rw [e]
  exact card_image_of_injective _ (fun _ _ he => mul_left_cancel₀ hc he)

theorem image_iso [DecidableEq Y] {f : X → Y} (hf : Isometry f) (A B : Finset X) :
    count (A.image f) (B.image f) = count A B :=
  image_scale (c := 1) (fun a b => by rw [hf.dist_eq,one_mul]) one_ne_zero A B

omit [MetricSpace X] [MetricSpace Y] in
theorem disjoint_image [DecidableEq Y] {f : X → Y} (hf : Function.Injective f)
    (h : Disjoint A B) : Disjoint (A.image f) (B.image f) := by
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,e⟩ := mem_image.mp hy'
  exact Finset.disjoint_left.mp h ha ((hf e) ▸ hb)

end

theorem attain (n : ℕ) :
    ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧ Disjoint A B ∧ count A B = minimum n := by
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq Plane (n+n)
  obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  have hb : (P \ A).card = n := by rw [card_sdiff_of_subset hA]; omega
  exact Nat.sInf_mem (s := {k : ℕ | ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧
    Disjoint A B ∧ count A B = k}) ⟨_,A,P \ A,ha,hb,Finset.disjoint_sdiff,rfl⟩

theorem lower {n : ℕ} {A B : Finset Plane} (ha : A.card = n) (hb : B.card = n)
    (hd : Disjoint A B) : minimum n ≤ count A B :=
  Nat.sInf_le (s := {k : ℕ | ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧
    Disjoint A B ∧ count A B = k}) ⟨A,B,ha,hb,hd,rfl⟩

abbrev planeC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem attain_complex (n : ℕ) :
    ∃ A B : Finset ℂ, A.card = n ∧ B.card = n ∧ Disjoint A B ∧ count A B = minimum n := by
  obtain ⟨A,B,ha,hb,hd,e⟩ := attain n
  exact ⟨A.image planeC,B.image planeC,
    (card_image_of_injective _ planeC.injective).trans ha,
    (card_image_of_injective _ planeC.injective).trans hb,
    disjoint_image planeC.injective hd,(image_iso planeC.isometry A B).trans e⟩

theorem lower_complex {n : ℕ} {A B : Finset ℂ} (ha : A.card = n) (hb : B.card = n)
    (hd : Disjoint A B) : minimum n ≤ count A B := by
  rw [← image_iso planeC.symm.isometry]
  exact lower ((card_image_of_injective _ planeC.symm.injective).trans ha)
    ((card_image_of_injective _ planeC.symm.injective).trans hb)
    (disjoint_image planeC.symm.injective hd)

theorem small_iff :
    Small ↔ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (minimum n : ℝ) ≤ c * bench n := by
  have hn (n : ℕ) : 0 ≤ bench n := by unfold bench; positivity
  simp only [Small,Asymptotics.isLittleO_iff,Real.norm_of_nonneg (hn _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem refutation_iff :
    (¬ Small) ↔ ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, ∀ A B : Finset ℂ,
      A.card = n → B.card = n → Disjoint A B → c * bench n < (count A B : ℝ) := by
  rw [small_iff]
  push Not
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    exact h.mono fun _ hn _ _ ha hb hd =>
      lt_of_lt_of_le hn (Nat.cast_le.mpr (lower_complex ha hb hd))
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,h.mono ?_⟩
    intro n hn
    obtain ⟨A,B,ha,hb,hd,e⟩ := attain_complex n
    rw [← e]
    exact hn A B ha hb hd

theorem small_witness (h : Small) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∃ A B : Finset ℂ, A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (count A B : ℝ) * Real.sqrt (Real.log (2 * ((A ∪ B).card : ℝ))) ≤
      c * ((A ∪ B).card : ℝ) := by
  filter_upwards [(small_iff.mp h) c hc,eventually_ge_atTop 2] with n he hn
  obtain ⟨A,B,ha,hb,hd,e⟩ := attain_complex n
  refine ⟨A,B,ha,hb,hd,?_⟩
  rw [e,card_union_of_disjoint hd,ha,hb,Nat.cast_add]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have ht : Real.sqrt (Real.log (2 * ((n : ℝ) + n))) ≤ 2 * Real.sqrt (Real.log n) := by
    have hh := Real.log_le_log (show (0:ℝ) < 2 * ((n:ℝ) + n) by positivity)
      (show 2 * ((n:ℝ) + n) ≤ (n:ℝ)^4 by
        nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith)
          (show (0:ℝ) ≤ (n:ℝ)^2 by positivity)])
    rw [Real.log_pow] at hh
    refine (Real.sqrt_le_sqrt hh).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [hs]
  rw [bench,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hl)] at he
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (by linarith only [he])

end Cross661
end

import Conjectures.ArxivProblems.HoweRigidTwo.Character

/-! Translating the simultaneous exceptional set estimate into a list
on which no character of the old quotient matches a quadratic character. -/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.Symbols
open NeighbourClass
noncomputable section

variable {G : Type*} [CommGroup G] [Fintype G] {B A : Finset ℕ}
    {s X Y z width C cap : ℕ}

def Clean (B : Finset ℕ) (b : ℕ → G) {R : ℕ} (r : ℕ → (ZMod R)ˣ) : Prop :=
  ∀ (μ : AddChar (Additive G) ℂ) (ξ : Char R), ξ^2 = 1 → ξ ≠ 1 →
    (B.card : ℝ) <
      ∑ i ∈ B, ‖1 - μ (Additive.ofMul (b i)) * ξ (Additive.ofMul (r i))‖ ^ 2

def weights (B : Finset ℕ) (b : ℕ → G) (μ : AddChar (Additive G) ℂ) (i : B) : ℝ :=
  (μ (Additive.ofMul (b i.val))).re

theorem distance {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {t : ℝ} (he : y = (t : ℂ)) :
    ‖1-x*y‖^2 = 2 - 2*(x.re*t) := by
  have hs : (x*y).re * (x*y).re + (x*y).im * (x*y).im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,norm_mul,hx,hy,one_mul,one_pow]
  have hr : (x*y).re = x.re*t := by simp [he]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im,← hr]
  linear_combination hs

theorem obstructed {R a : ℕ} [NeZero R]
    (b : ℕ → G) (r : ℕ → (ZMod R)ˣ)
    [∀ i : B, Fact i.val.Prime] (h4 : ∀ i ∈ B, i % 4 = 1)
    (hz : 2 < z) (hr : Squarefree R) (hlarge : ∀ q ∈ R.primeFactors, z ≤ q)
    (hwidth : R.primeFactors.card ≤ width) (hd : R ∣ a^2-1)
    (hlift : ∀ i ∈ B, (r i : ZMod R) = i) (h : ¬Clean B b r) :
    ∃ μ, Exceptional (fun i : B => i.val) (weights B b μ) z width a := by
  unfold Clean at h
  push Not at h
  obtain ⟨μ,ξ,hξ,hne,hdist⟩ := h
  obtain ⟨D,hzD,hD,he⟩ := represent hr hz hlarge ξ hξ hne
  refine ⟨μ,D,hzD,hr.squarefree_of_dvd hD,
    (card_le_card (Nat.primeFactors_mono hD (NeZero.ne R))).trans hwidth,?_,hD.trans hd⟩
  let F (i : ℕ) := ‖1 - μ (Additive.ofMul (b i)) * ξ (Additive.ofMul (r i))‖ ^ 2
  have hs : ∑ i ∈ B, F i = ∑ i : B, (2 - 2*(weights B b μ i * chi (D : ZMod i.val))) := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro i _
    exact distance (μ.norm_apply _) (ξ.norm_apply _)
      (he i.val (h4 i.val i.property) (r i) (hlift i.val i.property))
  change ∑ i ∈ B, F i ≤ (B.card : ℝ) at hdist
  rw [hs,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at hdist
  unfold Large
  rw [Fintype.card_coe]
  linarith

theorem clean_list (b : ℕ → G) (R : ℕ → ℕ) [∀ a, NeZero (R a)]
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (budget : Budget X s Y z width C cap)
    (hG : Fintype.card G ≤ C) (hs : s ≤ B.card) (hB : 0 < B.card)
    (hb : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ i ≤ X ∧ i % 4 = 1)
    (hz : 2 < z)
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ Y ∧ ∀ i ∈ B, ¬i ∣ a^2-1)
    (hr : ∀ a ∈ A, Squarefree (R a) ∧ (∀ q ∈ (R a).primeFactors, z ≤ q) ∧
      (R a).primeFactors.card ≤ width ∧ R a ∣ a^2-1 ∧ ∀ i ∈ B, (r a i : ZMod (R a)) = i)
    (hc : 2*cap ≤ A.card) :
    ∃ U ⊆ A, cap ≤ U.card ∧ ∀ a ∈ U, Clean B b (r a) := by
  letI : ∀ i : B, Fact i.val.Prime := fun i => ⟨(hb _ i.property).1⟩
  have d (μ : AddChar (Additive G) ℂ) :
      Data X (fun i : B => i.val) (weights B b μ) :=
    ⟨by rwa [Fintype.card_coe],Subtype.val_injective,
      fun i => (hb i i.property).2.2.1,fun i => (hb i i.property).2.1,
      fun i => (Complex.abs_re_le_norm _).trans_eq (μ.norm_apply _)⟩
  have hcard : Fintype.card (AddChar (Additive G) ℂ) ≤ C := by
    rw [AddChar.card_eq,Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
    exact hG
  let Z := A.filter (fun a => ¬Clean B b (r a))
  have hZ : Z.card ≤ cap := by
    apply exceptions (weights B b) d budget (by rwa [Fintype.card_coe]) hcard
    · intro a h
      obtain ⟨h₁,h₂,h₃⟩ := ha a (mem_filter.mp h).1
      exact ⟨h₁,h₂,fun i => h₃ _ i.property⟩
    · intro a h
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr a (mem_filter.mp h).1
      exact obstructed b (r a) (fun i hi => (hb i hi).2.2.2) hz h₁ h₂ h₃ h₄ h₅
        (mem_filter.mp h).2
  refine ⟨A \ Z,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff Z A
    omega
  · intro a h
    by_contra hno
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hno⟩)

end
end RigidTwo.Symbols

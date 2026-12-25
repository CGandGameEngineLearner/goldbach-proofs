import Mathlib
import Conjectures.Bsd.UpperSsBudgetsDeliverLong.Account

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Deliver (long branch).
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory

open Classical

theorem normalize {ι : Type} {M D : ℝ} (hM : 0 < M) (s : Finset ι)
    (F : ι → ι → ℝ)
    (h : ∀ m : s → ℝ, (∀ i, 0 < m i) → ∑ i, m i = M →
      (∑ i, ∑ j, if i=j then 0 else m i*m j*F i j) ≤ D*∑ i, (m i)^2)
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    off s m F ≤ D*∑ i ∈ s, (m i)^2 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [off]
  let k := M / ∑ i ∈ s, m i
  have hsum := Finset.sum_pos (fun i (_ : i ∈ s) => hm i) hs
  have hk : 0 < k := div_pos hM hsum
  have hn : ∑ i : s, k * m i = M := by
    rw [← Finset.mul_sum]
    rw [show (∑ i : s, m i) = ∑ i ∈ s, m i from s.sum_attach m]
    exact div_mul_cancel₀ M hsum.ne'
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, if i=j then 0 else k*m i*(k*m j)*F i j) ≤
      D * ∑ i ∈ s, (k*m i)^2 := by
    have r := h (fun i => k*m i) (fun i => mul_pos hk (hm _)) hn
    simp_rw [← Finset.sum_attach s]
    simpa using r
  apply le_of_mul_le_mul_left _ (pow_pos hk 2)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, if i=j then 0 else k*m i*(k*m j)*F i j := by
      have he : s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by ext; simp [and_assoc]
      rw [off, he, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.1=i.2
      · rw [if_neg (not_not.mpr h),if_pos h]
      · rw [if_pos h,if_neg h]; ring
    _ ≤ _ := h₁.trans (by rw [mul_left_comm (k^2)]; simp [mul_pow,← Finset.mul_sum])

variable {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {R : Tracks A θ}
variable {r K U D c : ℝ} {G : Gear r} {S : Scene} {d : Recipe} {spin : Bool}

theorem layout (hr : 0 < r) (hk : 1 ≤ K) (b : Budget G R χ K)
    (hs : Scenario G K S d U D c) (e : Return)
    (hp : e.p ∈ A) (hl : 100 * (U+1) < logp e.p)
    (ha : e.Accurate d θ S.X U)
    (hrk : d.rank = true → spin = false ∧ χ = clear ∧ e.ζ = 1) :
    LayoutBound A θ χ spin S.P S.X U D c e.ζ e.gap := by
  refine ⟨R, ?_⟩
  intro n s x m σ hx sep hm t a
  refine normalize (lt_of_lt_of_le zero_lt_one (S.target_lb d)) s _ ?_ hm
  intro M hM hn
  let f (i : s) : ℝ := if spin && σ i then -1 else 1
  let cells (i : s) : Cell :=
    ⟨x i,a i,M i,hM i,f i,by unfold f; split; exact .inr rfl; exact .inl rfl⟩
  let P : Picture s A := {
    S := S, t := t, d := d, e := e, U := U, C := cells
    jitter_ok := hs.regime.hj
    inside := fun i => hx i i.property
    apart := fun i j h => sep.spaced i i.property j j.property
      (fun he => h (Subtype.ext he))
    avoid := fun i j k h => sep.avoid i i.property j j.property k k.property
      (fun he => h (Subtype.ext he))
    rank := fun h => ⟨(hrk h).2.2, fun i => by simp [cells,f,(hrk h).1]⟩
    span := hl
    prime := hp }
  refine le_trans (le_of_eq ?_) (P.account hr hs hn ha hk b (fun h => (hrk h).2.1))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : mark spin (σ i) (σ j) = (P.C i).σ * (P.C j).σ := by
    change _ = f i * f j
    dsimp [mark,f]
    cases σ i <;> cases σ j <;> by_cases h : spin = true <;> simp [h]
  rw [mul_add,he]
  split <;> rfl

theorem Scenario.deliver {ζ : ℝ} (hs : Scenario G K S d U D c) (hr : 0 < r)
    (hk : 1 ≤ K) (b : Budget G R χ K)
    (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X))
    (hrk : d.rank = true → spin = false ∧ χ = clear ∧ ζ = 1) :
    CellBound A θ χ spin S.P S.X U D c ζ := by
  let a := 1 / exp (U/2+12*S.X)
  have hp : 0 < a := by unfold a; positivity
  refine ⟨max (100*(U+1)) (U/2+12*S.X), a^2, by positivity, ?_⟩
  intro p hA hl k hK hc
  let e : Return := ⟨p,k,ζ,hK,hz.imp_right And.left⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  refine layout hr hk b hs e hA h₁ ?_ hrk
  have h2a : 2 / exp (U/2+12*S.X) = a + a := by unfold a; ring
  constructor
  · rw [exp_neg]
    have : U/2+12*S.X ≤ e.gap :=
      le_trans (by linarith [logp_pos p, show p=e.p from rfl]) e.large
    have hexp := exp_le_exp.mpr this
    rw [inv_eq_one_div]
    calc 1 / exp e.gap ≤ 1 / exp (U/2+12*S.X) := one_div_le_one_div_of_le (exp_pos _) hexp
      _ ≤ 2 / exp (U/2+12*S.X) := div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le
  · change √(1+ζ*cos (2*k*θ p)) + (1-ζ)/2*d.η ≤ _
    have hsqrt : √(1+ζ*cos (2*k*θ p)) ≤ a := by
      rw [sqrt_le_iff]
      refine ⟨hp.le, ?_⟩
      obtain ⟨c1, c2⟩ := abs_lt.mp hc
      rcases hz with h|⟨h,_⟩ <;> rw [h] at c1 c2 ⊢ <;> linarith
    have he : (1-ζ)/2*d.η ≤ a := by
      rcases hz with h|⟨h,hu⟩
      · rw [h]; simp; exact hp.le
      have he : d.η ≤ a := by
        rw [hs.regime.hj]
        exact (jitter_high _).trans (one_div_le_one_div_of_le (exp_pos _)
          (exp_le_exp.mpr (by linarith [S.big])))
      rw [h]
      linarith
    rw [h2a]
    linarith

namespace Scene

def recipe (S : Scene) (rank : Bool) : Recipe where
  rank := rank
  N := if rank then ⌈S.X^12⌉₊ else 1
  η := jitter S.X
  pos := by
    split
    · exact Nat.ceil_pos.mpr (pow_pos (by linarith [S.big]) 12)
    · exact le_rfl
  test := by intro h; simp [h]
  jitter := jitter_pos _
  small := by
    have h1 := jitter_high S.X
    have h2 := add_one_le_exp (100*S.X)
    have h3 := S.big
    refine h1.trans ?_
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  integer := ⟨_,rfl⟩

theorem test_regime (S : Scene) : S.Regime (S.recipe false) :=
  ⟨rfl, by simpa [recipe] using one_le_pow₀ (n:=13) S.big, by simp [recipe]⟩

end Scene

def threshold (G : Gear r) (K : ℝ) := max 2 (10^20 * (K+G.charge+G.g))

theorem trial {ζ : ℝ}
    (h : threshold G K ≤ S.X) (hr : 0 < r) (hk : 1 ≤ K) (b : Budget G R χ K)
    (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X))
    (hu : U ≤ S.X^27) (hd : S.X^10 ≤ D) :
    CellBound A θ χ spin S.P S.X U D 0 ζ := by
  have hs : Scenario G K S (S.recipe false) U D 0 :=
    ⟨S.test_regime,hu,by simpa [Scene.recipe] using hd,le_refl _,by simp [Scene.recipe],
      fun _ => rfl,(max_le_iff.mp h).2⟩
  exact hs.deliver hr hk b hz (by simp [Scene.recipe])

theorem budgets_long (b : Budgets A θ χ r) (hr : 0 < r)
    (rt : ℕ) (ht : rt = 0 ∨ ((rt:ℝ) ≤ r ∧ χ = clear)) :
    CellLong A θ χ rt := by
  intro c hc
  have hr' : max c 0 < r := by
    refine max_lt ?_ hr
    rcases ht with h|⟨he,-⟩
    · rw [h] at hc; simp at hc; linarith
    · linarith
  obtain ⟨g,hg⟩ := Gear.choose hr hr'
  obtain ⟨T,k,hk',-,hb⟩ := b g
  refine ⟨max c 0,le_max_left _ _,24,by decide,?_⟩
  filter_upwards [eventually_ge_atTop (threshold g k)] with X h P hp hl hn
  obtain ⟨hx₂,hx⟩ := max_le_iff.mp h
  have hx₁ : 1 ≤ X := by linarith
  let S : Scene := ⟨X,hx₁,P,hp,by rw [hn]; push_cast; exact one_le_exp (by linarith)⟩
  constructor
  · exact trial (S:=S) h hr hk' hb (.inl rfl) le_rfl le_rfl
  rcases ht with hz|⟨-,hχ⟩
  · have hc0 : max c 0 = 0 := by
      rw [hz] at hc; simp at hc
      exact max_eq_right hc.le
    rw [hc0]
    exact trial (S:=S) h hr hk' hb (.inl rfl) le_rfl
      (pow_le_pow_right₀ hx₁ (by decide))
  have hn : ((S.recipe true).N : ℝ) ≤ X^13 := by
    change (⌈X^12⌉₊ : ℝ) ≤ _
    have h1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0:ℝ) ≤ X) 12)
    have h2 := one_le_pow₀ (n:=12) hx₁
    have h3 : X^13 = X * X^12 := by ring
    rw [h3]
    nlinarith
  have hs : Scenario g k S (S.recipe true) (X^27) (X^24) (max c 0) := by
    refine ⟨⟨rfl,hn,fun _ => ⟨Nat.le_ceil _,hl⟩⟩,le_rfl,?_,le_max_right _ _,fun _ => hg.le,
      by simp [Scene.recipe],hx⟩
    change ((S.recipe true).N : ℝ) * X^10 ≤ _
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
      (by rw [←pow_add]; exact pow_le_pow_right₀ hx₁ (by decide))
  exact hs.deliver hr hk' hb (.inl rfl) (fun _ => ⟨rfl,hχ,rfl⟩)

end OAI.NumberTheory.RankCircuits.Assembly

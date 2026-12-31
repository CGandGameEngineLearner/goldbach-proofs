import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroTile32

noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Finset MeasureTheory
open FlipHarm.Walsh
open Conjectures.Bsd.SeedTests.Window

variable {κ ι α β : Type*}

structure Pricing (u : κ → ℝ) (p : (κ → ℝ) → ℝ) (K : ℝ) : Prop where
  nonneg : ∀ f, 0 ≤ p f
  int : ∀ n : ℕ, 0 < n → ∀ A : Finset (Fin n), Integrable (Tensor.bill u p A) (gaussian n)
  cost : ∀ n : ℕ, 0 < n →
    (∑ A : Finset (Fin n), (A.card:ℝ) * Tensor.billMean u p A) ≤ K

namespace Pricing
variable {u : κ → ℝ} {p q : (κ → ℝ) → ℝ} {K L : ℝ}

lemma zero (u : κ → ℝ) : Pricing u (fun _ => 0) 0 := by
  constructor
  · exact fun _ => le_rfl
  · intro n _ A; exact integrable_const 0
  · intro n _; simp [Tensor.billMean,Tensor.bill]

lemma add (hp : Pricing u p K) (hq : Pricing u q L) :
    Pricing u (fun f => p f + q f) (K+L) := by
  refine ⟨fun f => add_nonneg (hp.nonneg f) (hq.nonneg f),
    fun n hn A => (hp.int n hn A).add (hq.int n hn A),?_⟩
  intro n hn
  refine le_trans (le_of_eq ?_) (add_le_add (hp.cost n hn) (hq.cost n hn))
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  have h := integral_add (hp.int n hn A) (hq.int n hn A)
  unfold Tensor.billMean Tensor.bill
  unfold Tensor.bill at h
  rw [h,add_div,mul_add]

lemma mul (hp : Pricing u p K) {c : ℝ} (hc : 0 ≤ c) :
    Pricing u (fun f => c * p f) (c*K) := by
  refine ⟨fun f => mul_nonneg hc (hp.nonneg f),
    fun n hn A => (hp.int n hn A).const_mul c,?_⟩
  intro n hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hp.cost n hn) hc)
  rw [mul_sum]
  apply sum_congr rfl
  intro A _
  unfold Tensor.billMean Tensor.bill
  rw [integral_const_mul]
  ring

lemma total (b : Finset α) (g : α → (κ → ℝ) → ℝ) (d : α → ℝ)
    (h : ∀ i ∈ b, Pricing u (g i) (d i)) :
    Pricing u (fun f => ∑ i ∈ b, g i f) (∑ i ∈ b, d i) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa using zero u
  | @insert i b hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma tile (T : Tile κ) (hr : Monotone (u ∘ T.k)) (h₀ : 0 ≤ u (T.k 0)) :
    Pricing u T.price (T.m^2 * billConstant) :=
  ⟨T.price_nonneg,fun _ _ => T.bill_int u,fun _ hn => T.bill_sum u hr h₀ hn⟩

end Pricing

variable (b : Finset α) (J : Finset β) (T : α → β → Tile κ)

/-- Translation and sign phases, including the long displacement,
do not enter the frequency derivative. -/
def amplitude (ph : α → β → ℝ → ℂ) (f : κ → ℝ) (i : α) (γ : ℝ) :=
  ∑ j ∈ J, ph i j γ * (T i j).m * (T i j).F f γ

theorem amplitude_diag (ph : α → β → ℝ → ℂ)
    (unit : ∀ i ∈ b, ∀ j ∈ J, ∀ γ, ‖ph i j γ‖ = 1)
    (z : ℝ → ℕ) {A : ℝ} (count : Count (fun γ => (z γ:ℝ)) A)
    (f : κ → ℝ) (s : Finset ℝ) :
    (∑ γ ∈ s, (z γ:ℝ) * diag b (amplitude J T ph f) γ) ≤
      (J.card:ℝ) * (2*A) * ∑ i ∈ b, ∑ j ∈ J, (T i j).price f := by
  rw [mul_sum]
  apply sum_cells
  intro i hi t
  have h (γ : ℝ) : ‖amplitude J T ph f i γ‖^2 ≤
      (J.card:ℝ) * ∑ j ∈ J, (T i j).m^2 * ‖(T i j).F f γ‖^2 := by
    unfold amplitude
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    have e := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ))
      (fun j => ‖ph i j γ * (T i j).m * (T i j).F f γ‖)
    simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at e
    apply e.trans_eq
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [norm_mul,norm_mul,unit i hi j hj γ,one_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs]
  apply (sum_le_sum fun γ (_ : γ ∈ t) => mul_le_mul_of_nonneg_left (h γ)
    (Nat.cast_nonneg (z γ))).trans
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  let p := T i j
  have hq := sample z count (p.derive f) (p.contG f) (p.integrable f) t
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (J.card:ℝ) * p.m^2 by positivity)).trans_eq ?_)
  · rw [mul_sum]
    exact sum_congr rfl fun γ _ => by dsimp [p];ring
  · unfold Tile.price; dsimp [p]; ring

/-- The single remaining analytic input is the explicit formula for the
cross-cell terms and an upper bound for its non-prime contributions. -/
theorem signed_kernel (s : Finset ι) (v θ : ι → ℝ) (l r : ι → κ) (u : κ → ℝ)
    (ph : α → β → ℝ → ℂ) (unit : ∀ i ∈ b, ∀ j ∈ J, ∀ γ, ‖ph i j γ‖ = 1)
    (hr : ∀ i ∈ b, ∀ j ∈ J, Monotone (u ∘ (T i j).k))
    (hu : ∀ i ∈ b, ∀ j ∈ J, 0 ≤ u ((T i j).k 0))
    {C K : ℝ} (hC : 0 ≤ C) {err : (κ → ℝ) → ℝ} (herr : Pricing u err K)
    (form : ∀ n : ℕ, Odd n → ∃ z : ℝ → ℕ,
      Count (fun γ => (z γ:ℝ)) (C * ((n:ℝ)+1)^3) ∧
      ∀ f : κ → ℝ, ∃ E : ℝ,
        HasSum (fun γ => (z γ:ℝ) * cross b (amplitude J T ph f) γ)
          (E - ∑ i ∈ s, v i * (f (l i) * f (r i)) * tr n (θ i)) ∧
        E ≤ err f * ((n:ℝ)+1)^3) :
    (∑ i ∈ s, v i * FlipHarm.Walsh.kernel (clip (u (l i))) (clip (u (r i))) (Real.cos (θ i))) ≤
      4 * (K + (J.card:ℝ)*(2*C) * ∑ i ∈ b, ∑ j ∈ J, (T i j).m^2 * billConstant) := by
  have h := Pricing.total (u:=u) b
    (fun i f => ∑ j ∈ J, (T i j).price f)
    (fun i => ∑ j ∈ J, (T i j).m^2 * billConstant) (fun i hi =>
      Pricing.total J (fun j => (T i j).price) (fun j => (T i j).m^2 * billConstant)
        (fun j hj => Pricing.tile (T i j) (hr i hi j hj) (hu i hi j hj)))
  have P := herr.add (h.mul (show 0 ≤ (J.card:ℝ)*(2*C) by positivity))
  refine Tensor.general_kernel s v θ l r u _ ?_ P.int P.nonneg P.cost
  apply quadratic s v θ l r _ b
  intro n hn f
  obtain ⟨z,hz,e⟩ := form n hn
  obtain ⟨E,he,hE⟩ := e f
  refine ⟨amplitude J T ph f,z,E,_,he,amplitude_diag b J T ph unit z hz f,?_⟩
  exact (add_le_add hE le_rfl).trans_eq (by ring)

end FlipHarm.Conductor.ZeroSquare
end

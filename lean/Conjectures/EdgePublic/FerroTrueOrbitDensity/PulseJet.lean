import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseSeries

noncomputable section
namespace FTOD.Pulse
open Finset Filter Asymptotics Module
open scoped Classical Topology
variable {V E : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Small (n : ℕ) {F : Type} [Norm F] (f : ℝ → F) :=
  f =O[𝓝[>] (0 : ℝ)] (fun r => r^n)

lemma power_bound {n m : ℕ} (h : n ≤ m) : Small n (fun r : ℝ => r^m) := by
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (zero_lt_one : (0 : ℝ) < 1))] with r hr hr'
  have hp : 0 < r := hr
  have ht : r < 1 := hr'
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^m),
    Real.norm_of_nonneg (by positivity : 0 ≤ r^n), one_mul]
  exact pow_le_pow_of_le_one hp.le ht.le h

omit [NormedSpace ℝ E] in
lemma small_sum {ι : Type} {n : ℕ} (s : Finset ι) (f : ι → ℝ → E) (h : ∀ j ∈ s, Small n (f j)) :
    Small n (fun r => ∑ j ∈ s, f j r) :=
  (IsBigO.sum h).congr_left fun r => by simp only [Finset.sum_apply]

lemma small_times {n : ℕ} {f : ℝ → E} (h : Small n f) (c : ℝ) (k : ℕ) :
    Small (k+n) (fun r => (r^k*c) • f r) := by
  have h' := (isBigO_refl (fun r : ℝ => r^k) (𝓝[>] 0)).smul (h.const_smul_left c)
  simpa only [Small,Pi.smul_apply,smul_smul,pow_add,smul_eq_mul] using h'

omit [NormedSpace ℝ E] in
lemma triangle_sum (n k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → E) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (i/k+1), f i j) =
      ∑ j ∈ range (n/k+1), ∑ t ∈ range (n-k*j+1), f (k*j+t) j := by
  rw [sum_sigma' (σ := fun _ => ℕ),sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij' (fun p _ => ⟨p.2,p.1-k*p.2⟩) (fun p _ => ⟨k*p.1+p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk,
      mul_comm j k,mul_comm i k] at hp ⊢
  · omega
  · omega
  · rw [Nat.add_sub_of_le hp.2]
  · rw [Nat.add_sub_cancel_left]
  · rw [Nat.add_sub_of_le hp.2]

def approx (h : V →ₗ[ℝ] E) (u : ℕ → Op V) (n : ℕ) (r : ℝ) (x : V) :=
  ∑ i ∈ range (n+1), r^i • h (u i x)

def Jet (h : V →ₗ[ℝ] E) (u : ℕ → Op V) (g : ℝ → V → E) :=
  ∀ n : ℕ, n < 10 → ∀ x, Small (n+1) (fun r => g r x - approx h u n r x)

def Step (g g' : ℝ → V → E) (k : ℕ) (P : Op V) :=
  ∀ n : ℕ, k*n < 10 → ∀ x, Small (k*(n+1)) (fun r => g' r x -
    ∑ j ∈ range (n+1), (r^(k*j)*((j.factorial:ℝ)⁻¹)) • g r ((P^j) x))

theorem approx_rise (h : V →ₗ[ℝ] E) (u : ℕ → Op V) (k n : ℕ) (hk : 0 < k)
    (P : Op V) (r : ℝ) (x : V) : approx h (rise u k P) n r x =
      ∑ j ∈ range (n/k+1), (r^(k*j)*((j.factorial:ℝ)⁻¹)) • approx h u (n-k*j) r ((P^j) x) := by
  simp only [approx,rise,LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_sum,map_smul,smul_sum]
  rw [triangle_sum n k hk]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  rw [Nat.add_sub_cancel_left,pow_add]
  simp only [smul_smul]
  ring_nf

theorem jet_zero (h : V →ₗ[ℝ] E) : Jet h unitSeq (fun _ => h) := by
  intro n _ x
  have h0 (r : ℝ) : approx h unitSeq n r x = h x := by
    unfold approx
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [unitSeq]
    · intro j _ hj
      simp [unitSeq,hj]
  simp only [h0, sub_self]
  exact isBigO_zero _ _


theorem Jet.step {h : V →ₗ[ℝ] E} {u : ℕ → Op V} {g g' : ℝ → V → E}
    {k : ℕ} {P : Op V} (hg : Jet h u g) (hk : 0 < k) (hs : Step g g' k P) :
    Jet h (rise u k P) g' := by
  intro n hn x
  have hq := Nat.div_add_mod n k
  have hq' := Nat.mod_lt n hk
  have he : n+1 ≤ k*(n/k+1) := by rw [mul_add,mul_one]; omega
  have h₁ := (hs (n/k) (by omega) x).trans (power_bound he)
  have h₂ := small_sum (n := n+1) (range (n/k+1))
    (fun j (r : ℝ) => (r^(k*j)*((j.factorial:ℝ)⁻¹)) •
      (g r ((P^j) x) - approx h u (n-k*j) r ((P^j) x))) (by
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hh : k*j ≤ n := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hj'
    have hr := small_times (hg (n-k*j) (by omega) ((P^j) x)) ((j.factorial:ℝ)⁻¹) (k*j)
    rw [show k*j+(n-k*j+1) = n+1 by omega] at hr
    exact hr)
  apply (h₁.add h₂).congr_left
  intro r
  simp only [approx_rise h u k n hk,smul_sub,sum_sub_distrib]
  abel

theorem Jet.alter {h : V →ₗ[ℝ] E} {u v : ℕ → Op V} {g : ℝ → V → E}
    (hg : Jet h u g) (he : ∀ i, i < 10 → u i = v i) : Jet h v g := by
  intro n hn x
  apply (hg n hn x).congr_left
  intro r
  unfold approx
  congr 1
  exact sum_congr rfl fun i hi => by rw [he i (by rw [mem_range] at hi; omega)]

theorem rise_five (u : ℕ → Op V) (P Q : Op V) (i : ℕ) (hi : i < 10) :
    rise (rise u 5 P) 5 Q i = rise u 5 (P+Q) i := by
  by_cases h : i < 5
  · simp [rise,show i/5=0 by omega]
  · simp [rise,show i/5=1 by omega,show (i-5)/5=0 by omega,
      sum_range_succ,mul_add,add_assoc]

theorem ordinary_steps {h : V →ₗ[ℝ] E} {g₁ g₂ g₃ : ℝ → V → E} {H T : Op V}
    (h₁ : Step (fun _ => h) g₁ 2 (front H T)) (h₂ : Step g₁ g₂ 2 (middle H T))
    (h₃ : Step g₂ g₃ 2 (front H T)) : Jet h (plain H T) g₃ :=
  (((jet_zero h).step (by decide) h₁).step (by decide) h₂).step (by decide) h₃

theorem inserted_steps {h : V →ₗ[ℝ] E} {g₁ g₂ g₃ g₄ g₅ : ℝ → V → E} {H T B : Op V}
    (h₁ : Step (fun _ => h) g₁ 2 (front H T)) (h₂ : Step g₁ g₂ 5 (H-T+B))
    (h₃ : Step g₂ g₃ 5 (-(H-T))) (h₄ : Step g₃ g₄ 2 (middle H T))
    (h₅ : Step g₄ g₅ 2 (front H T)) : Jet h (spiked H T B) g₅ := by
  have hp : Jet h (rise (lead (front H T)) 5 B) g₃ := by
    apply ((((jet_zero h).step (by decide) h₁).step (by decide) h₂).step (by decide) h₃).alter
    intro i hi
    rw [rise_five _ _ _ _ hi, show H-T+B+ -(H-T) = B by abel]
    rfl
  exact (hp.step (by decide) h₄).step (by decide) h₅

end FTOD.Pulse

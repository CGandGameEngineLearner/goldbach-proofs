import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackMixture

noncomputable section
namespace FTOD.Pack
open Finset NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {Ω J n : Type*} [Fintype Ω] [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]

namespace Draw
variable (μ : Draw Ω)

def joint (σ : J → Ω) : ℝ := ∏ x, μ.w (σ x)

omit [DecidableEq J] in
theorem joint_nn (σ : J → Ω) : 0 ≤ μ.joint σ :=
  prod_nonneg fun _ _ => μ.nn _

theorem joint_prob : ∑ σ : J → Ω, μ.joint σ = 1 := by
  unfold joint
  rw [← Fintype.prod_sum (fun (_ : J) i => μ.w i)]
  simp [μ.prob]

def mean (f : (J → Ω) → ℝ) := ∑ σ : J → Ω, μ.joint σ * f σ

theorem mean_const (c : ℝ) : μ.mean (fun _ : J → Ω => c) = c := by
  rw [mean,← sum_mul,μ.joint_prob,one_mul]

theorem mean_mono {f g : (J → Ω) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (μ.joint_nn σ)

theorem mean_mul (f : (J → Ω) → ℝ) (a : ℝ) :
    μ.mean (fun σ => a * f σ) = a * μ.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def exchange (x : J) (p : (J → Ω) × Ω) := (Function.update p.1 x p.2,p.1 x)

omit [Fintype J] [Fintype Ω] in
theorem exchange_invol (x : J) :
    Function.Involutive (exchange (Ω:=Ω) x) := by
  rintro ⟨σ,a⟩
  simp [exchange]

theorem exchange_mass (σ : J → Ω) (x : J) (a : Ω) :
    μ.joint (Function.update σ x a) * μ.w (σ x) = μ.joint σ * μ.w a := by
  rw [joint,joint,← prod_erase_mul _ _ (mem_univ x),← prod_erase_mul _ (fun x => μ.w (σ x))
    (mem_univ x),Function.update_self,mul_right_comm]
  congr 2
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem refresh (x : J) (f : (J → Ω) → ℝ) :
    μ.mean f = μ.mean (fun σ => ∑ a, μ.w a * f (Function.update σ x a)) := by
  let he : ((J → Ω) × Ω) ≃ ((J → Ω) × Ω) :=
    ⟨exchange x,exchange x,exchange_invol x,exchange_invol x⟩
  calc
    _ = ∑ p : (J → Ω) × Ω, μ.joint p.1 * μ.w p.2 * f p.1 := by
      rw [Fintype.sum_prod_type,mean]
      exact sum_congr rfl fun σ _ => by dsimp only; rw [← sum_mul,← mul_sum,μ.prob,mul_one]
    _ = _ := by
      rw [mean]
      simp_rw [mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv he _ _ ?_
      rintro ⟨σ,a⟩
      change μ.joint σ * μ.w a * f σ =
        μ.joint (Function.update σ x a) * (μ.w (σ x) *
          f (Function.update (Function.update σ x a) x (σ x)))
      rw [← mul_assoc,μ.exchange_mass,Function.update_idem,Function.update_eq_self]
end Draw

def factors (D : J → Ω → Mat n) (L : List J) (σ : J → Ω) : Mat n :=
  (L.map fun x => 1 + D x (σ x)).prod

variable (μ : Draw Ω) (D : J → Ω → Mat n) (Q : J → Mat n)

omit [Fintype Ω] [Fintype J] in
theorem factors_refresh (L : List J) {x : J} (hx : x ∉ L) (σ : J → Ω) (a : Ω) :
    factors D (x::L) (Function.update σ x a) = (1+D x a)*factors D L σ := by
  simp only [factors,List.map_cons,List.prod_cons,Function.update_self]
  refine congrArg (fun z : List (Mat n) => (1+D x a)*z.prod) (List.map_congr_left ?_)
  intro y hy
  rw [Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy))]

omit [Fintype Ω] [Fintype J] [DecidableEq J] in
theorem factors_commute (L : List J) (σ : J → Ω) (T : Mat n)
    (hc : ∀ y ∈ L, Commute T (D y (σ y))) :
    Commute (exp T) (factors D L σ) := by
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hA
  exact (Commute.one_right _).add_right (hc y hy).exp_left

def moment (L : List J) (X Y : Mat n) :=
  μ.mean (fun σ => pair (factors D L σ) X Y)

variable {ρ u : ℝ}

theorem moment_cons (L : List J) {x : J} (hx : x ∉ L)
    (hb : Budget μ (D x) (Q x) ρ u) (hu : u ≤ 1/12) (hr : rate ρ u ≤ 1)
    (hc : ∀ y ∈ L, ∀ a, Commute (Q x) (D y a)) (X Y : Mat n) :
    Real.exp (-rate ρ u) * moment μ D L (exp (Q x)*X) (exp (Q x)*Y) ≤ moment μ D (x::L) X Y ∧
    moment μ D (x::L) X Y ≤ Real.exp (rate ρ u) * moment μ D L (exp (Q x)*X) (exp (Q x)*Y) := by
  let f := fun σ => pair (factors D L σ) (exp (Q x)*X) (exp (Q x)*Y)
  let g := fun σ => pair (factors D (x::L) σ) X Y
  have he (σ : J → Ω) :
      Real.exp (-rate ρ u) * f σ ≤ (∑ a, μ.w a * g (Function.update σ x a)) ∧
      (∑ a, μ.w a * g (Function.update σ x a)) ≤ Real.exp (rate ρ u) * f σ := by
    have hs := shared_draw μ (D x) (Q x) (factors D L σ*X) (factors D L σ*Y) hb hu hr
    have hh := factors_commute D L σ (Q x) (fun y hy => hc y hy _)
    simpa only [f,g,pair,factors_refresh D L hx,← Matrix.mul_assoc,hh.eq] using hs
  change Real.exp _ * μ.mean f ≤ μ.mean g ∧ μ.mean g ≤ Real.exp _ * μ.mean f
  rw [μ.refresh x g,← μ.mean_mul,← μ.mean_mul]
  exact ⟨μ.mean_mono (fun σ => (he σ).1),μ.mean_mono (fun σ => (he σ).2)⟩

theorem independent_product
    (hb : ∀ x, Budget μ (D x) (Q x) ρ u) (hu : u ≤ 1/12) (hr : rate ρ u ≤ 1)
    (hq : ∀ x y, Commute (Q x) (Q y))
    (L : List J) (hl : L.Nodup)
    (hc : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ a, Commute (Q x) (D y a)) (X Y : Mat n) :
    let R := exp (∑ x ∈ L.toFinset, Q x)
    Real.exp (L.length * (-rate ρ u)) * pair R X Y ≤ moment μ D L X Y ∧
    moment μ D L X Y ≤ Real.exp (L.length * rate ρ u) * pair R X Y := by
  induction L generalizing X Y with
  | nil =>
    simp only [List.toFinset_nil,sum_empty,exp_zero,List.length_nil,Nat.cast_zero,zero_mul,
      Real.exp_zero,one_mul,moment,factors,List.map_nil,List.prod_nil,Draw.mean_const,le_refl,and_self]
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hl
    have hm := moment_cons μ D Q L hx (hb x) hu hr
      (fun y hy => hc x (by simp) y (by simp [hy]) (fun e => hx (e.symm ▸ hy))) X Y
    have hi := ih hL (fun i h j h' => hc i (by simp [h]) j (by simp [h']))
      (exp (Q x)*X) (exp (Q x)*Y)
    have hf := Commute.sum_left L.toFinset Q (Q x) (fun y _ => hq y x)
    have he : exp (∑ i ∈ (x::L).toFinset, Q i) =
        exp (∑ i ∈ L.toFinset, Q i) * exp (Q x) := by
      rw [List.toFinset_cons,sum_insert (by simpa using hx),add_comm,Matrix.exp_add_of_commute _ _ hf]
    have hp (c : ℝ) : Real.exp (((L.length+1 : ℕ):ℝ)*c) =
        Real.exp c * Real.exp (L.length*c) := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,Real.exp_add]
    dsimp only
    rw [he,List.length_cons,hp,hp,mul_assoc,mul_assoc]
    simp only [pair,Matrix.mul_assoc] at hi ⊢
    exact ⟨(mul_le_mul_of_nonneg_left hi.1 (Real.exp_pos _).le).trans hm.1,
      hm.2.trans (mul_le_mul_of_nonneg_left hi.2 (Real.exp_pos _).le)⟩

end FTOD.Pack

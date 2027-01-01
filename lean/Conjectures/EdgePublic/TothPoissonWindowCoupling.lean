import Mathlib
import Conjectures.EdgePublic.TothPoissonWindowCoupling.Transport
import Conjectures.EdgePublic.TothPoissonWindowCoupling.Ideal
import Conjectures.EdgePublic.TothConditionalHistoryPath.KPath
import Conjectures.EdgePublic.TothPoissonWindowCoupling.History

/-! ## From the uniform path comparison to the finite and Poisson time windows -/

section
open MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open scoped Classical
noncomputable section
namespace WindowCoupling

def expect {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (P : Θ → Y)
    (q : ℝ) (n : ℕ) (F : H n → ℝ) : ℝ :=
  ∫ θ, ((stage q)^[n] (fun p x => F (extractPath n (p ++ [x])))) [] (P θ) ∂ν

lemma to_observable {n : ℕ} {F : H n → ℝ} (hf : tests F) :
    Path765.observable (fun z => F (extractPath n z)) :=
  ⟨fun _ => hf.2.1 _,fun m => hf.1.comp (ext_meas n m),
   fun _ x y r hr h => hf.2.2 _ _ r hr (ext_coord n x y r hr h)⟩

lemma physical_eq (d l n : ℕ) (β : ℝ) (F : H n → ℝ) :
    physical d l n β F = avg d l β (Path765.actual d l (fun z => F (extractPath n z)) n) := by
  unfold physical Path765.actual
  simp only [ext_exact]

lemma stage_eq {n : ℕ} (η q : ℝ) (F : H n → ℝ) (m : ℕ) (w : List Y) :
    ((stage q)^[m] (fun p x => F (scaled η (extractPath n (p ++ [x]))))) w =
      Path765.rp η q (fun z => F (extractPath n z)) m (w.map (Path765.scl η)) := by
  induction m generalizing w with
  | zero =>
    funext x
    simp only [Function.iterate_zero_apply,Path765.rp]
    rw [← ext_scaled, List.map_append, List.map_singleton]
    rfl
  | succ m ih =>
    funext x
    rw [Function.iterate_succ_apply',stage,ih,List.map_append,List.map_singleton,Path765.rp]

lemma expect_eq {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (P : Θ → Y)
    (η q : ℝ) (n : ℕ) (F : H n → ℝ) :
    expect ν P q n (fun y => F (scaled η y)) =
      ∫ θ, Path765.rp η q (fun z => F (extractPath n z)) n [] (P θ) ∂ν := by
  unfold expect
  rw [stage_eq, List.map_nil]

end WindowCoupling
end
end

section
open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory
noncomputable section
namespace WindowCoupling

lemma start_law {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (P : Θ → Y) (hP : Measurable P) (hs : ∀ᵐ θ ∂ν, RefreshPath.State (P θ))
    (q : ℝ) (n : ℕ) (κ : Kernel Y (H n))
    (h : ∀ x : Y, RefreshPath.State x → IsProbabilityMeasure (κ x) ∧ (∀ᵐ z ∂κ x, cube z) ∧
      ∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → (∫ z, F z ∂κ x) =
        ((stage q)^[n] (fun p x => F (extractPath n (p ++ [x])))) [] x) :
    ∃ ρ : Measure (H n), IsProbabilityMeasure ρ ∧ (∀ᵐ z ∂ρ, cube z) ∧
      ∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → (∫ z, F z ∂ρ) = expect ν P q n F := by
  refine ⟨(κ.comap P hP) ∘ₘ ν, mix_law ν (κ.comap P hP)
    (fun F θ => ((stage q)^[n] (fun p x => F (extractPath n (p ++ [x])))) [] (P θ)) ?_⟩
  exact hs.mono fun θ hθ => h _ hθ

end WindowCoupling
end
end

section
open Usha411
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical

open WindowCoupling

/- The uniform-in-volume and parameter estimates below use the quantitative
path law (Usha411, ushuaia05). We instead compare one arbitrary observation
of the entire path and then produce an actual finite-to-continuous coupling. -/
set_option maxHeartbeats 2400000 in
theorem Conjectures.EdgePublic.TothPoissonWindowCoupling : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d →
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
let K := fun (f : Y → ℝ) (x : Y) =>
 ∑' i, ∑' j, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let H := fun n : ℕ => Fin (n+1) → Y
let act := fun (l n : ℕ) (F : H n → ℝ) =>
 avg l β (fun σ =>
 (∑ e : Fin n → E l, F (fun j => ranks l
  ((((List.finRange n).take j.val).map (fun i => step l (e i))).reverse.prod*σ))) /
  ((d:ℝ)*V l)^n)
let ideal := fun (n : ℕ) (F : H n → ℝ) =>
 let go := fun (h : List Y → Y → ℝ) (p : List Y) (x : Y) =>
  let g := h (p ++ [x])
  (1-lam)*g x + lam*K g x
 let last := fun (p : List Y) (x : Y) => F (fun j => ((p ++ [x])[j.val]?).getD 0)
 ∫ θ, (go^[n] last) [] (P θ) ∂ν
let gap := fun (n : ℕ) (p : H n × H n) (j : Fin (n+1)) (i : ℕ) =>
 |p.1 j i - η*p.2 j i|
let cost := fun (n : ℕ) (p : H n × H n) =>
 sSup {v : ℝ | ∃ j i, v = gap n p j i}
0 < lam ∧ lam ≤ η ∧ η < 1 ∧
∀ l : ℕ, ∃ γ : ∀ n : ℕ, MeasureTheory.Measure (H n × H n),
(∀ n : ℕ, MeasureTheory.IsProbabilityMeasure (γ n) ∧
 (∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
  (∫ p, F p.1 ∂γ n) = act l n F ∧ (∫ p, F p.2 ∂γ n) = ideal n F) ∧
 (∀ᵐ p ∂γ n, ∀ j i, p.1 j i ∈ Set.Icc (0:ℝ) 1 ∧ p.2 j i ∈ Set.Icc (0:ℝ) 1) ∧
 MeasureTheory.Integrable (cost n) (γ n) ∧
 (∫ p, cost n p ∂γ n) ≤ C*(1+(n:ℝ))*(Z (V l))^(-χ) ∧
 (∀ T : ℝ, 0 ≤ T → ∀ t : Fin n → ℝ, StrictMono t → (∀ j, 0 < t j ∧ t j ≤ T) →
  ∀ᵐ p ∂γ n, cost n p = sSup {v : ℝ | ∃ s ∈ Set.Icc (0:ℝ) T, ∃ i : ℕ,
    let j : Fin (n+1) := Fin.ofNat (n+1) ((Finset.univ.filter (fun a => t a ≤ s)).card)
    v = gap n p j i})) ∧
∀ T : ℝ, 0 ≤ T →
let term := fun n : ℕ =>
 Real.exp (-T) * T^n/(n.factorial:ℝ) * ∫ p, cost n p ∂γ n
Summable term ∧ (∑' n, term n) ≤ C*(1+T)*(Z (V l))^(-χ))) := by
  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  have hb' : 1 < b := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨b,hb',?_⟩
  intro M hM
  obtain ⟨P₀,c,N₀,hP₀,hc,_,hsp⟩ := hw hM
  obtain ⟨L,hL,N₁,hla⟩ := lambdaRate hd M
  obtain ⟨T,hT,N₂,het⟩ := etaWindow hd M
  obtain ⟨A,hA,hfin⟩ := topUniform d (N₀+N₁+N₂) (by positivity : 0 < P₀+4)
    (by positivity : 0 < 40*(T+2*L))
  refine ⟨4*A,by positivity,?_⟩
  intro β hbβ hβM X₀ E₀ tip touches Ω m μ hμ bells count hr hm hp quiet st
    π hπ hpath orbit free η i y one two lam X₁ E₁ V₁ st₁ net₁ avg₁ len₁ above₁ ranks₁
    Θ ms ν hν U P hU hP hu hlaw hs Y₁ sort K Z χ H₁ act ideal gap₁ cost₁
  have hβ := hb'.trans_le hbβ
  have hb0 : β₀_Q5 d ≤ β := by linarith only [hb,hbβ]
  have hβ0 := zero_lt_one.trans hβ
  have he : 0 ≤ η := ENNReal.toReal_nonneg
  have hl : lam ≤ η := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ h => h.1)
  have hs0 := RefreshPath.initial_states hu hlaw hs
  have he1 : η < 1 := by
    exact lt_of_le_of_lt (TothCapstone.prob_free_zero_le_one_sub_exp (d:=d) hβ0 μ bells
      hr hm hp π (hpath β hβ0.le le_rfl)) (sub_lt_self _ (Real.exp_pos _))
  obtain ⟨c₀,N₃,hc₀,_,hlo⟩ := lambda_L_bounds hd (hb.trans_lt hM)
  have hl0 : 0 < lam := positive_of_approx
    (Z:=fun l => Z_fn (V d l : ℝ)) (a:=fun l => lambda_L d l (by omega) β)
    (M:=N₃) (N:=N₁) (L:=L) (exists_N_Z_fn_ge d hd) (chi_exp_pos hd) hc₀
    (fun l h => (hlo l β h (hb.trans hbβ) hβM).1)
    (fun l h => (hla l β h hβ hb0 hβM Ω μ bells hr hm hp π hπ hpath i).1)
  have hl1 := hl.trans he1.le
  refine ⟨hl0,hl,he1,?_⟩
  intro l
  have hz : 0 < Z_fn (V d l:ℝ)^(-chi_exp d) :=
    Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  refine all_times (l:=l) hd β η A _ hβ0.le he he1.le hA hz (expect ν P lam) ?_
  intro n
  obtain ⟨ρ,hρ,hsup,hint⟩ := start_law ν P hP hs0 lam n (pathKernel (nextKernel lam) n)
    (path_law (step_law lam hl0.le hl1) n)
  refine ⟨ρ,hρ,hsup,hint,?_⟩
  intro F hf
  have hz1 : (∫ y, F (scaled η y) ∂ρ) = expect ν P lam n (fun y => F (scaled η y)) :=
    hint (fun y => F (scaled η y)) (hf.1.comp (meas_scaled n η)) (fun y => hf.2.1 _)
  rw [hz1]
  refine hfin l n _ _ (physical_bound hd hβ0.le hf.2.1) ?_ ?_
  · rw [← hz1]
    exact (test_bound (fun y => hf.2.1 (scaled η y))).trans (by norm_num)
  intro hN
  have spec := hsp l β (by omega) hbβ hβM
  refine ⟨spec.hinv_sqrt_k.trans (mul_le_mul_of_nonneg_right (by linarith) hz.le),?_⟩
  intro hn
  obtain ⟨hla',heta'⟩ := hla l β (by omega) hβ hb0 hβM Ω μ bells hr hm hp π hπ hpath i
  have hf' := to_observable hf
  have hj := single hd hβ0.le spec hn _ hf'
  have hi := station spec.hk_ge16 hn ((by norm_num : (0:ℝ) ≤ 1/4).trans spec.heta_lo)
    spec.heta_hi (hc.le.trans spec.hlam_lo) spec.hlam_hi he he1.le hl0.le hl1
    hf' hU hP hu hlaw hs
  rw [physical_eq,expect_eq]
  exact combine (by positivity : 0 ≤ 1+(n:ℝ)) (Real.sqrt_nonneg _) hj hi
    (het l β (by omega) hβ hb0 hβM) heta'
    ((abs_sub_le _ _ _).trans (add_le_add (topBall spec hβ0.le) hla'))

end

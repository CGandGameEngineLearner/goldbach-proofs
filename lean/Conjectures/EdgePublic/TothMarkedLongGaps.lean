import Mathlib
import Conjectures.EdgePublic.TothMarkedLongGaps.Asymptotic
import Conjectures.EdgePublic.TothMarkedLongGaps.SafeUnif

open Mark783 Filter
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel WindowParamsQ31 LocalRateAndBoxQ3

theorem Conjectures.EdgePublic.TothMarkedLongGaps : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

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

∀ η : ℝ, 0 < η → η ≤ 1 →
 Filter.Tendsto (fun l => avg l β (fun σ => if l+3 ≤ len l σ 0 then (1:ℝ) else 0))
 Filter.atTop (nhds η) →

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ (r m : ℕ) (a b : Fin m → Fin r), Function.Injective a → Function.Injective b →
∀ (L : ℕ) (root : ∀ l, Fin r → X l), (∀ l, L ≤ l → Function.Injective (root l)) →
∀ cut : ℕ → ℕ, Filter.Tendsto cut Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => (cut l:ℝ)/V l) Filter.atTop (nhds 0) →
let d0 := fun (l : ℕ) (σ : Equiv.Perm (X l)) x j =>
 Nat.iterate (σ : X l → X l) j x
let gap := fun (l : ℕ) (σ : Equiv.Perm (X l)) i =>
 ((List.range (V l+1)).filter (fun k => decide (0 < k ∧
  ∃ j, d0 l σ (root l i) k = root l j))).headD 0
let ends := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 d0 l σ (root l i) (gap l σ i) = root l j
let J := fun (l : ℕ) (σ : Equiv.Perm (X l)) i j =>
 if gap l σ i ≤ cut l ∧ ends l σ i j then gap l σ i else 0
let event := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 (∀ i, cut l < gap l σ i ↔ ∃ u, a u = i) ∧
 (∀ j, (∀ i, J l σ i j = 0) ↔ ∃ u, b u = j)
let residual := fun (l : ℕ) (σ : Equiv.Perm (X l)) (n : ℕ) =>
 let cnt := fun k : ℕ => ∑ x : X l, if k ≤ len l σ x ∧
   (∀ j : Fin r, ∀ u : Fin (V l), d0 l σ x u.val ≠ root l j)
   then (1:ℝ)/len l σ x else 0
 ((((Finset.range (V l+1)).filter (fun k => (n:ℝ) < cnt k)).sup id:ℕ):ℝ)/V l
∀ (W : Type) [MeasurableSpace W] (κ : MeasureTheory.Measure W) [MeasureTheory.IsProbabilityMeasure κ]
 (q : W → Fin (m+1) → ℝ), Measurable q →
 (∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1) →
 (∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
 (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ)) →
∀ (τ : Equiv.Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ),
 Continuous (Function.uncurry f) → (∀ x y, |f x y| ≤ 1) →
let ideal := (∫ w, ∫ θ, f (fun i => η*q w i.castSucc)
 (fun j => η*q w (Fin.last m)*P θ j) ∂ν ∂κ)/(m.factorial:ℝ)
let err := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 if event l σ then
  (if ∀ i, ends l σ (a i) (b (τ i)) then
   f (fun i => (gap l σ (a i):ℝ)/V l) (residual l σ) else 0) - ideal else 0

∀ g : ℕ → (Fin r → Fin r → ℕ) → ℝ, (∀ l j, |g l j| ≤ 1) →
 Filter.Tendsto (fun l => avg l β (fun σ => g l (J l σ)*err l σ)) Filter.atTop (nhds 0))) := by
  classical
  intro d hd
  obtain ⟨u,hu,hit⟩ := hits hd
  obtain ⟨v,_,hw⟩ := exists_window_params_spec hd
  refine ⟨max u v,hu.trans_le (le_max_left _ _),?_⟩
  intro β hb
  obtain ⟨huβ,hvβ⟩ := max_le_iff.mp hb
  have hβ : 0 ≤ β := by linarith only [hu,huβ]
  obtain ⟨D,c,N,_,_,_,hspec⟩ := hw (M := β+1) (by linarith only [hvβ])
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c :=
    (eventually_ge_atTop N).mono fun l hl => hspec l β hl hvβ (by linarith)
  intro X E V step net avg len η hη hη1 hlen Θ _ ν _ S P hU hP hu' hlaw hp
    r m a b ha hb' L root hroot cut hc hcv d0 gap ends J event residual
    W _ κ _ q hq hs hM τ f hf hbnd ideal err g hg
  have hi : |ideal| ≤ 1 := ideal_le (ν:=ν) (κ:=κ) (P:=P) (q:=q) (η:=η) hbnd
  have hobs (l : ℕ) (σ : Equiv.Perm (X l)) :
      g l (J l σ) * err l σ = obs (root l) (cut l) a b τ f ideal (g l) σ := by
    have hr : residual l σ = Mark783.residual (root l) σ := by
      funext n
      simp only [residual, Mark783.residual, V, TorusModel.V, len, TorusModel.len, d0, Mark783.d0]
      congr!
    have hite {α : Type} {p : Prop} {a b : Decidable p} : @ite α p a = @ite α p b := by
      rw [Subsingleton.elim a b]
    have hj : J l σ = Mark783.J (root l) (cut l) σ := by
      funext i j
      simp only [J, Mark783.J, ends, Mark783.ends, gap, Mark783.gap, d0, Mark783.d0, V, TorusModel.V]
      congr!
      exact hite
    simp only [obs, err, Mark783.err, event, Mark783.event, hj, ends, Mark783.ends,
      gap, Mark783.gap, d0, Mark783.d0, hr, V, TorusModel.V]
    congr! <;> exact hite
  simp only [hobs]
  refine Mark783.finish (root:=root) (a:=a) (b:=b) (τ:=τ) (η:=η) (g:=g)
    hd hβ (hit β huβ) sp hlen hc hcv hbnd hi hg ?_
  intro ε hε
  obtain ⟨B,hB,hmod⟩ := exists_mod f hf hbnd hε
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop L] with l hl
  intro σ T hT h he
  exact safe_unif hq hs hM hU hP hu' hlaw hp hη.le hη1 hf hbnd hε.le hB hmod
    (hroot l hl) ha hb' hT h he τ

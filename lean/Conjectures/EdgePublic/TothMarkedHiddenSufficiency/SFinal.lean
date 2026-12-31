import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.STotal
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup8

namespace Mask847
open Mark783 Filter
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel WindowParamsQ31 LocalRateAndBoxQ3

set_option maxHeartbeats 700000 in
theorem final (mix : ∀ {d : ℕ} {β M D c η : ℝ} (hd : 3 ≤ d), 0 ≤ β → HitSmall d β →
    0 ≤ D → 0 < c → (∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c) →
    Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (nhds η) →
    MixClaim d β η) : (by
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

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

∀ B : ∀ l, E l → Set ℝ, (∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β) →
let vol := fun l => ∑ u : E l, (MeasureTheory.volume (B l u)).toReal
let visible := fun l w w' => ∀ u A, MeasurableSet A →
 num l w u (A \ B l u) = num l w' u (A \ B l u)

Filter.Tendsto vol Filter.atTop Filter.atTop →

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

∀ (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E l) (A : ∀ l, Fin (k l) → Set ℝ), (∀ l j, MeasurableSet (A l j)) →
∀ g : ℕ → W0 → ℝ, (∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1) →
 (∀ l w v, (∀ j, num l w (u l j) (A l j \ B l (u l j)) = num l v (u l j) (A l j \ B l (u l j))) → J l (endp l w) = J l (endp l v) → g l w = g l v) →
 Filter.Tendsto (fun l => ∫ w, g l w*err l (endp l w) ∂ρ) Filter.atTop (nhds 0))) := by
  classical
  intro d hd
  obtain ⟨u,hu,hit⟩ := hits hd
  obtain ⟨v,_,hw⟩ := exists_window_params_spec hd
  refine ⟨max u v,hu.trans_le (le_max_left _ _),?_⟩
  intro β hb
  obtain ⟨huβ,hvβ⟩ := max_le_iff.mp hb
  have hβ : 0 < β := by linarith only [hu,huβ]
  obtain ⟨D,c,K,hD,hc,_,hspec⟩ := hw (M := β+1) (by linarith only [hvβ])
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c :=
    (eventually_ge_atTop K).mono fun l hl => hspec l β hl hvβ (by linarith)
  intro X E V step net avg len η hη hη1 hlen Θ _ ν _ S P hU hP hu' hlaw hp
    W0 _ ρ _ N e t num ht hm hcnt run endp B hB vol visible hv
    r m a b ha hb' L root hroot cut hcut hcv d0 gap ends J event residual
    W _ κ _ q hq hs hM τ f hf hbnd ideal err k z A hA g hg hg'
  have hi : |ideal| ≤ 1 := ideal_le (ν:=ν) (κ:=κ) (P:=P) (q:=q) (η:=η) hbnd
  have hR : REst m η f ideal := by
    intro ε hε
    obtain ⟨L',hL,hmod⟩ := exists_mod f hf hbnd hε
    refine ⟨L',hL,?_⟩
    intro d' l' r' k' root' hr a' b' ha' hb'' s σ T hT h he τ'
    exact safe_unif hq hs hM hU hP hu' hlaw hp hη.le hη1 hf hbnd hε.le hL hmod
      hr ha' hb'' hT h he τ'
  have hite {α : Type} {p : Prop} {a b : Decidable p} : @ite α p a = @ite α p b := by
    rw [Subsingleton.elim a b]
  have hj (l : ℕ) (σ : Equiv.Perm (X l)) : J l σ = Mark783.J (root l) (cut l) σ := by
    funext i j
    simp only [J, Mark783.J, ends, Mark783.ends, gap, Mark783.gap, d0, Mark783.d0, V, TorusModel.V]
    congr!
    exact hite
  have herr (l : ℕ) (σ : Equiv.Perm (X l)) :
      err l σ = Mark783.err (root l) (cut l) a b τ f ideal σ := by
    have hr : residual l σ = Mark783.residual (root l) σ := by
      funext n
      simp only [residual, Mark783.residual, V, TorusModel.V, len, TorusModel.len, d0, Mark783.d0]
      congr!
    simp only [err, Mark783.err, event, Mark783.event, hj, ends, Mark783.ends,
      gap, Mark783.gap, d0, Mark783.d0, hr, V, TorusModel.V]
    congr! <;> exact hite
  have hmix : MixClaim d β η := mix hd hβ.le (hit β huβ) hD.le hc sp hlen
  simp only [hj] at hg'
  simp only [herr]
  exact transfer (ρ:=ρ) (η:=η) (cut:=cut) (I:=ideal) (k:=k) hd hβ (hit β huβ) hmix N e t ht hm hcnt B hB hv root
    ((eventually_ge_atTop L).mono hroot) τ ha hb' hcut hcv hf hbnd hi hR z A hA g hg hg'

end Mask847

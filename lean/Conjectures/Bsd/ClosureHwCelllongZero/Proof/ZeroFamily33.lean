import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S6
/- Preserve the actual zero measures alongside the lift data.
Derived from the shared lift projection in the CellshortFlip proof. -/
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences.Lift
open Set hiding unit
open Systems hiding frobAt
open Filter Topology MeasureTheory Zeros FlipHarm.Conductor
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (𝒢 : Lift G) [𝒢.Analytic]

set_option maxHeartbeats 2500000 in
theorem seriesInput33 [𝒢.IsDense] {θ : ℕ → ℝ} {ψ : ℕ → G → ℂ} {a : ℕ → ℝ → ℂ}
    (s : 𝒢.Series θ ψ a) : ∃ l : LiftInput θ G, ∀ n : ℕ, Odd n → Zeta.Obeys (l.a n) ((n:ℝ)+1) 0 (l.z n) := by
  obtain ⟨η,w⟩ := exists_window
  have one : IsUnitary ⊤ (1 : G → ℂ) 1 := by
    simpa only [unit_top] using (isUnitary_unit (H := (⊤ : Subgroup G)) isOpen_univ)
  have formula {ρ : G → ℂ} {m : ℕ} (u : IsUnitary ⊤ ρ m) :
      𝒢.HasFormula ρ (𝒢.zeros ρ) := Classical.epsilon_spec (𝒢.exists_formula ⟨u.1,u.2⟩)
  have o := s.obeys
  have u := s.unitary
  have b (n : ℕ) : ∀ y, ‖a n y‖ ≤ (n:ℝ)+1 := by
    intro y
    simpa using ((o n).bound y).trans ((u n).le 1)
  let L : LiftInput θ G := {
    μ := primeMeasure
    small := fun K => primeMeasure_lt_top
    atoms := fun k => primeMeasure_log
    ψ := ψ
    a := a
    r := fun n => mult ⊤ (ψ n) 1
    z := fun n => 𝒢.zeros (ψ n)
    hu := fun n => (u n).le
    one := fun n => (u n).one
    hψ := fun n => (u n).continuous
    ha := fun n => (o n).measurable
    hbnd := fun n => (o n).bound
    mx := fun n => 𝒢.maximum_fixed (fun i => ψ (powers n i))
      (fun i => ⟨(u (powers n i)).1,(u (powers n i)).2⟩)
    eq := fun i _ h₁ h₂ h₃ => (o i).eq h₁ h₂ h₃
    frob := 𝒢.frob
    R := IsConj
    dense := IsDense.out (𝒢:=𝒢)
    hs := s.values
    hb := by
      intro n _
      filter_upwards [s.powers n] with p hp h j hj
      rw [hp h j hj,Complex.ofReal_re]
    η := η
    q := cosine η
    hc := contDiff_and_hasCompactSupport_wave w
    cont := w.smooth.continuous
    hk := w.compact
    he := w.nonneg
    hf := transform_truncatedCharacter w
    hq := w.cosine_nonneg
    hw := w.one_le
    z₀ := 𝒢.zeros 1
    four := by
      intro n
      let ρ := ![(1:G → ℂ),1,ψ 1,ψ n]
      have v : ∀ i, IsUnitary ⊤ (ρ i) (![1,1,2,n+1] i) :=
        Fin.forall_fin_succ.2 ⟨one,Fin.forall_fin_succ.2 ⟨one,Fin.forall_fin_two.2 ⟨u 1,u n⟩⟩⟩
      have H := 𝒢.maximum_fixed ρ (fun i => ⟨(v i).1,(v i).2⟩)
      have ez : (fun i => 𝒢.zeros (ρ i)) = ![𝒢.zeros 1,𝒢.zeros 1,𝒢.zeros (ψ 1),𝒢.zeros (ψ n)] := by
        funext i;fin_cases i <;> rfl
      rw [ez] at H
      exact H
    hz := fun n t => ((near_le w (o n)).choose_spec t).1
    hD := by
      obtain ⟨D,hd⟩ := near_le w (formula one).choose_spec.1
      exact ⟨D,fun t => (hd t).2⟩
    H := fun n => LFun.arch LFun.k0 (a n)
    D := fun n => LFun.arch LFun.k1 (a n)
    E := fun n => LFun.arch LFun.k2 (a n)
    st := fun n => (o n).formula.sparse.summable_mul LFun.small_logElem
    sd := fun n => (o n).formula.sparse.summable_mul LFun.small_pole
    dl := fun n _ hu => (o n).formula.sparse.hasDerivAt_logProd hu
    dh := fun n _ hs => LFun.hasDerivAt_archimedean_k0 (o n).measurable (b n) hs
    dd := fun n _ hs => LFun.hasDerivAt_archimedean_k1 (o n).measurable (b n) hs
    de := fun n => LFun.arch_k2_half _ (a n) (b n)
    formula := by
      intro n hn
      obtain ⟨B,A,F⟩ := (o n).formula.second
      simp only [s.zeroOdd n hn,Nat.cast_zero,zero_mul,zero_add] at F
      exact ⟨B,A,F⟩
  }
  refine ⟨L,?_⟩
  intro n hn
  change Zeta.Obeys (a n) ((n:ℝ)+1) 0 (𝒢.zeros (ψ n))
  have ho := o n
  rw [(u n).one,Complex.norm_natCast,Nat.cast_add,Nat.cast_one,s.zeroOdd n hn,Nat.cast_zero] at ho
  exact ho

end GaussianFoundations.SlidingFunctions.Consequences.Lift

namespace FlipHarm.Conductor.ZeroSquare
open Filter GaussianFoundations.Zeros
open Conjectures.Bsd.SeedEc (Env curveTrace)
open Conjectures.Bsd.SeedTests.Window (colored)
open ShortPhase.PrimePair.OddEuler
open OddSite28 OddSite28.EC
open GaussianFoundations.SlidingFunctions.Consequences
open GaussianFoundations.EllipticCurves (Holds)
open scoped Real

structure Family (e : Env) where
  C : ℝ
  pos : 0 ≤ C
  a : ℕ → ℝ → ℂ
  z : ℕ → ℝ → ℕ
  obeys : ∀ n : ℕ, Odd n → Zeta.Obeys (a n) ((n:ℝ)+1) 0 (z n)
  count : ∀ n : ℕ, Odd n → Count (fun γ => (z n γ:ℝ)) (C*((n:ℝ)+1)^3)
  atoms : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, (⟨p,hp⟩ : Nat.Primes) ∉ e.bad →
    ∀ j : ℕ, 0 < j → ∀ n : ℕ,
      a n (j*Real.log p) = (tr n (j * colored e.θ e.flip ⟨p,hp⟩) : ℂ)

lemma mul_cos_eq {x y : ℝ} (h : Real.cos x = Real.cos y) (j : ℕ) :
    Real.cos (j*x) = Real.cos (j*y) := by
  have step (n : ℕ) (t : ℝ) :
      Real.cos (((n+2:ℕ):ℝ)*t) + Real.cos (n*t) =
        2 * Real.cos (((n+1:ℕ):ℝ)*t) * Real.cos t := by
    rw [show ((n+2:ℕ):ℝ)*t = ((n+1:ℕ):ℝ)*t+t by push_cast;ring,
      show (n:ℝ)*t = ((n+1:ℕ):ℝ)*t-t by push_cast;ring,Real.cos_add,Real.cos_sub]
    ring
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h
  | more n hn hn' =>
    have hx := step n x
    rw [hn,hn',h] at hx
    exact add_right_cancel (hx.trans (step n y).symm)

lemma tr_of_cos {x y : ℝ} (h : Real.cos x = Real.cos y) (n : ℕ) : tr n x = tr n y := by
  induction n using Nat.twoStepInduction with
  | zero => rw [tr_zero,tr_zero]
  | one => rw [tr_one,tr_one,h]
  | more n hn hn' =>
    have hx := tr_step n x
    rw [hn,hn',tr_one,h,← tr_one] at hx
    exact add_right_cancel (hx.trans (tr_step n y).symm)

lemma real_color (e : Env) (p : Good e) :
    Real.cos (theta e p.val.val) = Real.cos (colored e.θ e.flip p.val) := by
  letI : (E e).IsElliptic := SymRep.twisted_Q e
  have h := GaussianFoundations.Fourth.elliptic_curves ℚ (E e)
  rw [theta_eq]
  obtain ⟨hn,hg,ht⟩ := local_trace _ h p.val (SymRep.twisted_good e p)
  have ha : t e p.val = angle e p.val := by
    unfold t GaussianFoundations.EllipticCurves.angle E
    rw [ht,hn]
    change Real.arccos ((curveTrace _ p.val:ℝ) / _) = _
    rw [← angle_eq e _ p.property,mul_div_cancel_left₀ _ (by
      have := p.val.property.pos
      positivity)]
    exact Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)

  rw [ha]
  have pp := p.val.property.pos
  apply mul_left_cancel₀ (show (2:ℝ)*√(p.val.val:ℝ) ≠ 0 by positivity)
  exact (angle_eq e p.val p.property).trans (ShortFrob.curve_cos e true p.val p.property).symm

set_option maxHeartbeats 2200000 in
theorem family (e : Env) : Nonempty (Family e) := by
  letI : (E e).IsElliptic := SymRep.twisted_Q e
  apply with_shared_lift
  intro G _ _ _ 𝒢 _ _ systems
  obtain ⟨ψ,a,sys⟩ := systems (E e) inferInstance
  change 𝒢.Series (theta e) ψ a at sys
  obtain ⟨l,ho⟩ := 𝒢.seriesInput33 sys
  obtain ⟨d,hd⟩ := l.hD
  have hK := (cost_pos (atHeight l.q (l.z 1) 0 + 8*capCost l.η) 0 d).le
  refine ⟨⟨_,hK,l.a,l.z,ho,?_,?_⟩⟩
  · intro n hn
    have hp : 1 ≤ n := by obtain ⟨k,hk⟩ := hn;omega
    have h := direct_count (φ:=l.ψ 1) (ψ:=l.ψ n) l.η l.q l.hc l.cont l.hk l.he l.hf
      l.hq l.hw n hp (fun g => by have hx := l.hu 1 g; norm_num at hx; exact hx)
      (fun g => by simpa using l.hu n g) (by norm_num [l.one]) (by simp [l.one])
      (l.hψ 1) (l.hψ n) l.frob l.R l.dense (by
        filter_upwards [l.hs 1,l.hs n] with p h₁ h₂ hprime g hconj
        exact ⟨theta e p,by rw [h₁ hprime g hconj,Complex.ofReal_re,tr_one];ring,
          by rw [h₂ hprime g hconj,Complex.ofReal_re]⟩)
      _ _ _ (l.four n) (l.hz n) hd
    exact h
  · have hw := uniform_atoms l.μ l.small l.atoms l.ψ l.a l.r l.z l.hu l.hψ l.ha l.hbnd l.mx l.eq
      l.frob l.R l.dense _ l.hs l.hb
    filter_upwards [hw] with p hp prime good j hj n
    rw [hp prime j hj n]
    exact congrArg Complex.ofReal (tr_of_cos (mul_cos_eq
      (real_color e ⟨⟨p,prime⟩,good⟩) j) n)

end FlipHarm.Conductor.ZeroSquare
end

import Conjectures.Bsd.LfunctionRational.Part59
import Conjectures.Bsd.ClosureShaGaloisOfConj

noncomputable section
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.ShaFiniteness

private abbrev padEmb {p : Nat.Primes} (e : ℂ ≃+* Cp p) :=
  (e.symm.toRingHom.comp (algebraMap (Padic p.val) (Cp p))).toRatAlgHom

private theorem algebraicPad {p : Nat.Primes} (e : ℂ ≃+* Cp p) (z : ℂ)
    (hz : IsAlgebraic (padEmb e).fieldRange z) : IsAlgebraic (Padic p.val) (e z) := by
  let j := padEmb e
  let a := j.equivFieldRange
  have he : (algebraMap (Padic p.val) (Cp p)).comp a.symm.toRingHom =
      e.toRingHom.comp (algebraMap j.fieldRange ℂ) := by
    ext x
    obtain ⟨t,rfl⟩ := a.surjective x
    change algebraMap (Padic p.val) (Cp p) (a.symm (a t)) = e ((a t : j.fieldRange) : ℂ)
    rw [AlgEquiv.symm_apply_apply]
    change _ = e (e.symm (algebraMap (Padic p.val) (Cp p) t))
    rw [RingEquiv.apply_symm_apply]
  exact hz.ringHom_of_comp_eq a.symm.toRingHom e.toRingHom a.symm.injective he

private theorem ratPad {p : Nat.Primes} (e : ℂ ≃+* Cp p) (z : ℂ)
    (hz : z ∈ alg) : IsAlgebraic (Padic p.val) (e z) := by
  have h : IsAlgebraic ℚ z := mem_algebraicClosure_iff.mp hz
  exact h.ringHom_of_comp_eq (algebraMap ℚ (Padic p.val)) e.toRingHom
    (algebraMap ℚ (Padic p.val)).injective (Subsingleton.elim _ _)

theorem Conjectures.Bsd.ClosureShaLocalCenterInertiaGridStage : ∀ (E : OAI.NumberTheory.RankCircuits.EC.Model)
  (p : Nat.Primes) [Fact p.val.Prime] (m : ℕ) [NeZero m]
  (u : OAI.NumberTheory.ShaFiniteness.AutC → OAI.NumberTheory.RankCircuits.EC.Pt),
  E.Good p → ¬ p.val ∣ m →
  (∀ g : OAI.NumberTheory.ShaFiniteness.AutC, m • u g = 0) →
  (∃ K₀ : OAI.NumberTheory.ShaFiniteness.Amb, NumberField K₀ ∧
    ∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K₀ → u g = 0) →
  (∀ X : OAI.NumberTheory.RankCircuits.EC.Pt,
    X ∈ OAI.NumberTheory.RankCircuits.EC.grid m →
      E.T.x X ∈ OAI.NumberTheory.ShaFiniteness.alg ∧
      E.T.y X ∈ OAI.NumberTheory.ShaFiniteness.alg) →
  let Pad := ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p;
  let Qp : Pad → OAI.NumberTheory.ShaFiniteness.Amb := fun e =>
    ((e.symm.toRingHom.comp
      (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p))).toRatAlgHom).fieldRange;
  let U : Pad → OAI.NumberTheory.ShaFiniteness.Amb := fun e =>
    Qp e ⊔ IntermediateField.adjoin ℚ {z : ℂ |
      ∃ n : ℕ, ¬ p.val ∣ n ∧ z ^ n = 1};
  let K : OAI.NumberTheory.ShaFiniteness.Amb :=
    IntermediateField.adjoin ℚ {z : ℂ |
      ∃ X : OAI.NumberTheory.RankCircuits.EC.Pt,
        X ∈ OAI.NumberTheory.RankCircuits.EC.grid m ∧
          (z = E.T.x X ∨ z = E.T.y X)};
  let L : OAI.NumberTheory.ShaFiniteness.Amb :=
    OAI.NumberTheory.ShaFiniteness.invariants
      {g : OAI.NumberTheory.ShaFiniteness.AutC |
        OAI.NumberTheory.ShaFiniteness.Fixes g K ∧ u g = 0};
  (∀ e : Pad, ∃ C : OAI.NumberTheory.RankCircuits.EC.Pt,
    ∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g (Qp e) →
        E.auto g C + u g = C) →
  (∀ (e : Pad) (g : OAI.NumberTheory.ShaFiniteness.AutC),
    OAI.NumberTheory.ShaFiniteness.Fixes g (Qp e) →
      ∀ z : ℂ, IsAlgebraic (Padic p.val) (e z) →
        ‖e (g z)‖ = ‖e z‖) →
  (∀ (e : Pad) (g : OAI.NumberTheory.ShaFiniteness.AutC),
    OAI.NumberTheory.ShaFiniteness.Fixes g (U e) →
      ∀ z : ℂ, IsAlgebraic (Padic p.val) (e z) → ‖e z‖ ≤ 1 →
        ‖e (g z - z)‖ < 1) →
  (∀ (e : Pad) (X : OAI.NumberTheory.RankCircuits.EC.Pt),
    X ∈ OAI.NumberTheory.RankCircuits.EC.grid m → X ≠ 0 →
      E.rho (OAI.NumberTheory.RankCircuits.EC.World.fin (p := p) e) X = 1) →
  (∀ (e : Pad) (C : OAI.NumberTheory.RankCircuits.EC.Pt),
    (∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g (Qp e) →
        E.auto g C + u g = C) →
    IsAlgebraic (Padic p.val) (e (E.T.x C)) ∧
      IsAlgebraic (Padic p.val) (e (E.T.y C))) ∧
  (∀ (e : Pad) (g : OAI.NumberTheory.ShaFiniteness.AutC)
    (P : OAI.NumberTheory.RankCircuits.EC.Pt),
    OAI.NumberTheory.ShaFiniteness.Fixes g (U e) →
      IsAlgebraic (Padic p.val) (e (E.T.x P)) →
      IsAlgebraic (Padic p.val) (e (E.T.y P)) →
      E.rho (OAI.NumberTheory.RankCircuits.EC.World.fin (p := p) e) (E.auto g P - P) < 1) ∧
  (∀ (e : Pad) (g : OAI.NumberTheory.ShaFiniteness.AutC),
    OAI.NumberTheory.ShaFiniteness.Fixes g (U e) →
      ∀ X : OAI.NumberTheory.RankCircuits.EC.Pt,
        X ∈ OAI.NumberTheory.RankCircuits.EC.grid m → E.auto g X = X) ∧
  (∀ (e : Pad) (g : OAI.NumberTheory.ShaFiniteness.AutC),
    OAI.NumberTheory.ShaFiniteness.Fixes g (U e) → u g = 0) ∧
  (∀ (e : Pad) (g : OAI.NumberTheory.ShaFiniteness.AutC),
    OAI.NumberTheory.ShaFiniteness.Fixes g (U e) →
      OAI.NumberTheory.ShaFiniteness.Fixes g K ∧
      OAI.NumberTheory.ShaFiniteness.Fixes g L) := by
  classical
  intro E p _ m _ u hgood hm hgrid _ halg Pad Qp U K L hcenter hnorm hres htors
  have restrict (e : Pad) (g : AutC) (hg : Fixes g (U e)) : Fixes g (Qp e) :=
    fun z hz => hg z ((show Qp e ≤ U e from le_sup_left) hz)
  have ctAlg (e : Pad) (C : EC.Pt)
      (hc : ∀ g : AutC, Fixes g (Qp e) → E.auto g C + u g = C) :
      IsAlgebraic (Padic p.val) (e (E.T.x C)) ∧
        IsAlgebraic (Padic p.val) (e (E.T.y C)) := by
    have hc' (g : AutC) (hg : Fixes g (Qp e)) : E.auto g C = C - u g :=
      eq_sub_of_add_eq (hc g hg)
    constructor
    · apply algebraicPad e
      let s : Set ℂ := Set.range (fun t : EC.Grid m => E.T.x (C - (t : EC.Pt)))
      apply ConjGaloisAux.isAlgebraic_of_finite_orbit (s := s) (Set.finite_range _)
      intro g hg
      refine ⟨⟨u g,EC.mem_grid.mpr (hgrid g)⟩,?_⟩
      change E.T.x (C - u g) = g (E.T.x C)
      rw [←hc' g hg,E.auto_x]
    · apply algebraicPad e
      let s : Set ℂ := Set.range (fun t : EC.Grid m => E.T.y (C - (t : EC.Pt)))
      apply ConjGaloisAux.isAlgebraic_of_finite_orbit (s := s) (Set.finite_range _)
      intro g hg
      refine ⟨⟨u g,EC.mem_grid.mpr (hgrid g)⟩,?_⟩
      change E.T.y (C - u g) = g (E.T.y C)
      rw [←hc' g hg,E.auto_y]
  have rhoInv (e : Pad) (g : AutC) (hg : Fixes g (U e)) (P : EC.Pt)
      (hx : IsAlgebraic (Padic p.val) (e (E.T.x P))) :
      E.rho (.fin e) (E.auto g P) = E.rho (.fin e) P := by
    by_cases hp : P = 0
    · simp [hp]
    · have hgn : E.auto g P ≠ 0 := (E.auto g).map_ne_zero_iff.mpr hp
      simp only [EC.Model.rho,hgn,hp,ite_false,EC.World.v_fin,E.auto_x]
      rw [hnorm e g (restrict e g hg) _ hx]
  have closeP (e : Pad) (g : AutC) (P : EC.Pt) (hg : Fixes g (U e))
      (hx : IsAlgebraic (Padic p.val) (e (E.T.x P)))
      (hy : IsAlgebraic (Padic p.val) (e (E.T.y P))) :
      E.rho (.fin e) (E.auto g P - P) < 1 := by
    by_cases hsmall : E.rho (.fin e) P < 1
    · rw [sub_eq_add_neg]
      apply (E.rho_ultra (.fin e) (E.auto g P) (-P)).trans_lt
      rwa [E.rho_neg,rhoInv e g hg P hx,max_self]
    · have hp : E.rho (.fin e) P = 1 :=
        le_antisymm (E.rho_le_one ..) (le_of_not_gt hsmall)
      have hq : E.rho (.fin e) (E.auto g P) = 1 := (rhoInv e g hg P hx).trans hp
      have hi := E.xy_int (.fin e) hp
      have hx' := hres e g hg _ hx hi.1
      have hy' := hres e g hg _ hy hi.2
      have low := E.xy_lower (.fin e) hq hp
      rw [hgood.unit e,Real.sqrt_one,one_mul,EC.World.v_fin,EC.World.v_fin,
        E.auto_x,E.auto_y] at low
      exact low.trans_lt (max_lt hx' hy')
  have fixGrid (e : Pad) (g : AutC) (hg : Fixes g (U e)) (X : EC.Pt)
      (hX : X ∈ EC.grid m) : E.auto g X = X := by
    have ax := ratPad e _ (halg X hX).1
    have ay := ratPad e _ (halg X hX).2
    have hs := closeP e g X hg ax ay
    have hd : E.auto g X - X ∈ EC.grid m := by
      apply (EC.grid m).sub_mem _ hX
      rw [EC.mem_grid,←map_nsmul,EC.mem_grid.mp hX,map_zero]
    by_contra hn
    rw [htors e _ hd (sub_ne_zero.mpr hn)] at hs
    exact (lt_irrefl (1:ℝ)) hs
  have kill (e : Pad) (g : AutC) (hg : Fixes g (U e)) : u g = 0 := by
    obtain ⟨C,hC⟩ := hcenter e
    obtain ⟨hx,hy⟩ := ctAlg e C hC
    have hs := closeP e g C hg hx hy
    have he : E.auto g C = C - u g := eq_sub_of_add_eq (hC g (restrict e g hg))
    rw [he,show C - u g - C = -(u g) by abel,E.rho_neg] at hs
    by_contra hn
    rw [htors e _ (EC.mem_grid.mpr (hgrid g)) hn] at hs
    exact (lt_irrefl (1:ℝ)) hs
  refine ⟨ctAlg,closeP,fixGrid,kill,?_⟩
  intro e g hg
  have hfix : Fixes g K := by
    have hK : K ≤ invariants ({g} : Set AutC) := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro z ⟨X,hX,hz⟩
      change ∀ f ∈ ({g} : Set AutC), f z = z
      intro f hf
      have heq : f = g := by simpa using hf
      subst f
      rcases hz with rfl|rfl
      · exact (E.auto_x g X).symm.trans (congrArg E.T.x (fixGrid e g hg X hX))
      · exact (E.auto_y g X).symm.trans (congrArg E.T.y (fixGrid e g hg X hX))
    intro z hz
    have hz' := hK hz
    change ∀ f ∈ ({g} : Set AutC), f z = z at hz'
    exact hz' g (Set.mem_singleton g)
  refine ⟨hfix, fun z hz => ?_⟩
  change ∀ f ∈ {f : AutC | Fixes f K ∧ u f = 0}, f z = z at hz
  exact hz g ⟨hfix,kill e g hg⟩

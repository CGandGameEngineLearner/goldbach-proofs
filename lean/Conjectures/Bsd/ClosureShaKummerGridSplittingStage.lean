import Mathlib
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.ClosureShaGaloisOfConj
import Conjectures.Bsd.ClosureShaFixerInvariants
import Conjectures.Bsd.ClosureShaIndexFixer

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC in
set_option maxHeartbeats 2200000 in
theorem Conjectures.Bsd.ClosureShaKummerGridSplittingStage : (∀ (E : OAI.NumberTheory.RankCircuits.EC.Model)
  (m : ℕ) [NeZero m]
  (c : OAI.NumberTheory.ShaFiniteness.AutC → OAI.NumberTheory.RankCircuits.EC.Pt)
  (Q : OAI.NumberTheory.RankCircuits.EC.Pt),
  (∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
    c (g * h) = c g + E.auto g (c h)) →
  (∃ K₀ : OAI.NumberTheory.ShaFiniteness.Amb, NumberField K₀ ∧
    ∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K₀ → c g = 0) →
  (∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
    m • c g = E.auto g Q - Q) →
  let K : OAI.NumberTheory.ShaFiniteness.Amb :=
    IntermediateField.adjoin ℚ
      {z : ℂ | ∃ X : OAI.NumberTheory.RankCircuits.EC.Pt,
        X ∈ OAI.NumberTheory.RankCircuits.EC.grid m ∧
          (z = E.T.x X ∨ z = E.T.y X)};
  ∃ hK : NumberField K,
    letI : NumberField K := hK;
    IsGalois ℚ K ∧ Module.finrank ℚ K ≤ m ^ 4 ∧
    (∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K ↔
        ∀ X : OAI.NumberTheory.RankCircuits.EC.Pt,
          X ∈ OAI.NumberTheory.RankCircuits.EC.grid m → E.auto g X = X) ∧
    ∃ P : OAI.NumberTheory.RankCircuits.EC.Pt,
      m • P = Q ∧
      E.T.x P ∈ OAI.NumberTheory.ShaFiniteness.alg ∧
      E.T.y P ∈ OAI.NumberTheory.ShaFiniteness.alg ∧
      let u : OAI.NumberTheory.ShaFiniteness.AutC → OAI.NumberTheory.RankCircuits.EC.Pt :=
        fun g => c g - (E.auto g P - P);
      (∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
        u (g * h) = u g + E.auto g (u h)) ∧
      (∀ g : OAI.NumberTheory.ShaFiniteness.AutC, m • u g = 0) ∧
      (∃ K₁ : OAI.NumberTheory.ShaFiniteness.Amb, NumberField K₁ ∧
        ∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
          OAI.NumberTheory.ShaFiniteness.Fixes g K₁ → u g = 0) ∧
      (∀ (X : OAI.NumberTheory.RankCircuits.EC.Pt)
        (g : OAI.NumberTheory.ShaFiniteness.AutC),
        E.auto g (X + P) + u g = X + P ↔ E.auto g X + c g = X) ∧
      let L : OAI.NumberTheory.ShaFiniteness.Amb :=
        OAI.NumberTheory.ShaFiniteness.invariants
          {g : OAI.NumberTheory.ShaFiniteness.AutC |
            OAI.NumberTheory.ShaFiniteness.Fixes g K ∧ u g = 0};
      ∃ hL : NumberField L,
        letI : NumberField L := hL;
        K ≤ L ∧ IsGalois ℚ L ∧ Module.finrank ℚ L ≤ m ^ 6 ∧
        (∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
          OAI.NumberTheory.ShaFiniteness.Fixes g L ↔
            OAI.NumberTheory.ShaFiniteness.Fixes g K ∧ u g = 0) ∧
        (∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
          OAI.NumberTheory.ShaFiniteness.embC L g =
            OAI.NumberTheory.ShaFiniteness.embC L h → u g = u h)) := by
  classical
  intro E m _ c Q hc h₀ hm K
  obtain ⟨K₀, hf₀, hc₀⟩ := h₀
  let : NumberField K₀ := hf₀
  have gridMap (g : AutC) (X : Pt) (h : X ∈ grid m) : E.auto g X ∈ grid m := by
    rw [mem_grid, ← map_nsmul, mem_grid.mp h, map_zero]
  have finiteOrbit (P : Pt) (hP : ∀ g : AutC, Fixes g K₀ → m • E.auto g P = m • P)
      (f : Pt → ℂ) (h : ∀ (g : AutC) (X : Pt), f (E.auto g X) = g (f X)) :
      IsAlgebraic ℚ (f P) := by
    have hp : IsAlgebraic K₀ (f P) := by
      apply ConjGaloisAux.isAlgebraic_of_finite_orbit
        (Set.finite_range (fun Z : Grid m => f (Z.val + P)))
      intro g hg
      have hZ : E.auto g P - P ∈ grid m := by
        rw [mem_grid, smul_sub, hP g hg, sub_self]
      exact ⟨⟨_, hZ⟩, by change f (E.auto g P - P + P) = _; rw [sub_add_cancel, h]⟩
    exact hp.isIntegral.trans_isAlgebraic ℚ
  let S : Set ℂ := {z | ∃ X : Pt, X ∈ grid m ∧ (z = E.T.x X ∨ z = E.T.y X)}
  have fs : S.Finite := by
    apply ((Set.finite_range (fun X : Grid m => E.T.x X.val)).union
        (Set.finite_range (fun X : Grid m => E.T.y X.val))).subset
    rintro _ ⟨X, h, rfl|rfl⟩
    · exact Or.inl ⟨⟨_, h⟩, rfl⟩
    · exact Or.inr ⟨⟨_, h⟩, rfl⟩
  have si : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z ⟨X, hX, hz⟩
    have orbit : ∀ g : AutC, Fixes g K₀ → m • E.auto g X = m • X := by
      intro g _
      rw [mem_grid.mp (gridMap g X hX), mem_grid.mp hX]
    rcases hz with rfl|rfl
    · exact (finiteOrbit X orbit E.T.x E.auto_x).isIntegral
    · exact (finiteOrbit X orbit E.T.y E.auto_y).isIntegral
  let : Finite S := fs
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin si
  let hK : NumberField K := NumberField.of_module_finite ℚ K
  have decidePt (g : AutC) (X : Pt) (hx : g (E.T.x X) = E.T.x X)
      (hy : g (E.T.y X) = E.T.y X) : E.auto g X = X :=
    E.curve.ext (by simp) ((E.auto_x g X).trans hx) ((E.auto_y g X).trans hy)
  have fixK (g : AutC) : Fixes g K ↔ ∀ X : Pt, X ∈ grid m → E.auto g X = X := by
    constructor
    · intro hg X hX
      exact decidePt g X (hg _ (IntermediateField.subset_adjoin ℚ S ⟨X, hX, Or.inl rfl⟩))
        (hg _ (IntermediateField.subset_adjoin ℚ S ⟨X, hX, Or.inr rfl⟩))
    · intro h
      have inc : K ≤ invariants {g} := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro z ⟨X, hX, hz⟩ k (rfl : k = g)
        rcases hz with rfl|rfl
        · exact (E.auto_x _ X).symm.trans (congrArg E.T.x (h X hX))
        · exact (E.auto_y _ X).symm.trans (congrArg E.T.y (h X hX))
      exact fun _ hz => inc hz g rfl
  have normalK (g f : AutC) (hf : Fixes f K) : Fixes (g⁻¹ * f * g) K := by
    apply (fixK _).mpr
    intro X hX
    rw [E.auto_mul, E.auto_mul, (fixK f).mp hf _ (gridMap g X hX),
      ← E.auto_mul, inv_mul_cancel, E.auto_one]
  let X : Grid m := Grid.pair (1, 0)
  let Y : Grid m := Grid.pair (0, 1)
  have spanGrid (Z : Grid m) : ∃ i j : ℕ, Z.val = i • X.val + j • Y.val := by
    obtain ⟨⟨v,w⟩, rfl⟩ := Grid.pair_bijective.2 Z
    refine ⟨v.val, w.val, ?_⟩
    have decomp : (v,w) = v.val • ((1,0) : ZMod m × ZMod m) + w.val • ((0,1) : ZMod m × ZMod m) := by
      ext <;> simp [nsmul_eq_mul]
    change ((Grid.pair (v,w) : Grid m) : Pt) = _
    rw [decomp, map_add, map_nsmul, map_nsmul]
    rfl
  let sig := fun (g : AutC) (Z : Grid m) => (⟨_, gridMap g Z.val Z.property⟩ : Grid m)
  let code := fun g : AutC => (sig g X, sig g Y)
  have det (g h : AutC) (he : code g = code h) : Fixes (g⁻¹ * h) K := by
    have hx : E.auto g X.val = E.auto h X.val := congrArg Subtype.val (congrArg Prod.fst he)
    have hy : E.auto g Y.val = E.auto h Y.val := congrArg Subtype.val (congrArg Prod.snd he)
    apply (fixK _).mpr
    intro Z hz
    obtain ⟨i, j, hZ⟩ := spanGrid ⟨Z,hz⟩
    change Z = _ at hZ
    have eq : E.auto g Z = E.auto h Z := by
      rw [hZ, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, hx, hy]
    rw [E.auto_mul, ← eq, ← E.auto_mul, inv_mul_cancel, E.auto_one]
  have rank (B : Amb) [NumberField B] {A : Type} [Fintype A] (lab : AutC → A)
      (faith : ∀ g h, lab g = lab h → Fixes (g⁻¹ * h) B) :
      Module.finrank ℚ B ≤ Fintype.card A := by
    let lift := Function.surjInv (ConjGaloisAux.onto B)
    have right : Function.RightInverse lift (embC B) := Function.rightInverse_surjInv _
    rw [← AlgHom.card ℚ B ℂ]
    apply Fintype.card_le_of_injective (fun e => lab (lift e))
    intro i j eq
    exact (right i).symm.trans ((OrbitFixerAux.embC_eq.mpr
      (faith _ _ eq)).trans (right j))
  have kbd : Module.finrank ℚ K ≤ m ^ 4 := by
    refine (rank K code det).trans_eq ?_
    rw [Fintype.card_prod, Grid.card]
    ring
  refine ⟨hK, Conjectures.Bsd.ClosureShaGaloisOfConj K normalK, kbd, fixK, ?_⟩
  let P : Pt := DivisibleBy.div Q m
  have hP : m • P = Q := DivisibleBy.div_cancel Q (NeZero.ne m)
  have orbitP : ∀ g : AutC, Fixes g K₀ → m • E.auto g P = m • P := by
    intro g hg
    have hn := hm g
    rw [hc₀ g hg, smul_zero] at hn
    rw [← map_nsmul, hP, sub_eq_zero.mp hn.symm]
  have ax := finiteOrbit P orbitP E.T.x E.auto_x
  have ay := finiteOrbit P orbitP E.T.y E.auto_y
  let u := fun g : AutC => c g - (E.auto g P - P)
  have uc (g h : AutC) : u (g*h) = u g + E.auto g (u h) := by
    dsimp only [u]
    rw [hc, E.auto_mul, map_sub, map_sub]
    abel
  have ut (g : AutC) : m • u g = 0 := by
    dsimp only [u]
    rw [smul_sub, hm, smul_sub, ← map_nsmul, hP, sub_self]
  let T : Amb := IntermediateField.adjoin ℚ {E.T.x P, E.T.y P}
  let : FiniteDimensional ℚ T := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ax.isIntegral
    · exact ay.isIntegral
  let : NumberField T := NumberField.of_module_finite ℚ T
  let B : Amb := K ⊔ (K₀ ⊔ T)
  have kB : K ≤ B := le_sup_left
  have ub (g : AutC) (hg : Fixes g B) : u g = 0 := by
    have a₀ : K₀ ≤ B := le_trans le_sup_left le_sup_right
    have aT : T ≤ B := le_trans le_sup_right le_sup_right
    have fP : E.auto g P = P :=
      decidePt g P (hg _ (aT (IntermediateField.subset_adjoin _ _ (by simp))))
        (hg _ (aT (IntermediateField.subset_adjoin _ _ (by simp))))
    dsimp only [u]
    rw [hc₀ g (fun _ hz => hg _ (a₀ hz)), fP, sub_self, sub_zero]
  have cov (X : Pt) (g : AutC) : E.auto g (X + P) + u g = X + P ↔ E.auto g X + c g = X := by
    dsimp only [u]
    rw [map_add, show E.auto g X + E.auto g P + (c g - (E.auto g P - P)) =
      E.auto g X + c g + P by abel, add_left_inj]
  refine ⟨P, hP, mem_algebraicClosure_iff.mpr ax, mem_algebraicClosure_iff.mpr ay,
    uc, ut, ⟨B, inferInstance, ub⟩, cov, ?_⟩
  intro L
  have u1 : u 1 = 0 := by
    have h := uc 1 1
    rw [one_mul, E.auto_one] at h
    exact add_left_cancel ((add_zero (u 1)).trans h).symm
  have same (g h : AutC) : u (g⁻¹ * h) = 0 ↔ u g = u h := by
    have eq := uc g (g⁻¹*h)
    rw [mul_inv_cancel_left] at eq
    constructor
    · intro h0
      rw [h0, map_zero, add_zero] at eq
      exact eq.symm
    · intro he
      apply (E.auto g).injective
      rw [map_zero]
      exact add_left_cancel (eq.symm.trans (he.symm.trans (add_zero (u g)).symm))
  let H : Subgroup AutC := {
    carrier := {g | Fixes g K ∧ u g = 0}
    one_mem' := ⟨(fixer K).one_mem, u1⟩
    mul_mem' := by
      rintro g h ⟨fg,zg⟩ ⟨fh,zh⟩
      exact ⟨(fixer K).mul_mem fg fh, by rw [uc,zg,zh,map_zero,add_zero]⟩
    inv_mem' := by
      rintro g ⟨fg,zg⟩
      exact ⟨(fixer K).inv_mem fg, by simpa only [mul_one] using (same g 1).mpr (zg.trans u1.symm)⟩
  }
  have sub : fixer B ≤ H := fun g hg => ⟨fun x hx => hg x (kB hx), ub g hg⟩
  have fixL (g : AutC) : Fixes g L ↔ Fixes g K ∧ u g = 0 := by
    change g ∈ fixer (invariants (H : Set AutC)) ↔ g ∈ H
    rw [Conjectures.Bsd.ClosureShaFixerInvariants H B sub]
  have lB : L ≤ B := by
    intro z hz
    apply ConjGaloisAux.mem_iff_fixed.mpr
    exact fun g hg => hz g (sub hg)
  let : FiniteDimensional ℚ L := FiniteDimensional.of_injective
    (IntermediateField.inclusion lB).toLinearMap (IntermediateField.inclusion lB).injective
  let hL : NumberField L := NumberField.of_module_finite ℚ L
  have normalL (g f : AutC) (h : Fixes f L) : Fixes (g⁻¹*f*g) L := by
    obtain ⟨hf, hu⟩ := (fixL f).mp h
    apply (fixL _).mpr
    refine ⟨normalK _ f hf, ?_⟩
    rw [mul_assoc, same, uc, hu, zero_add]
    exact ((fixK f).mp hf (u g) (mem_grid.mpr (ut g))).symm
  have lbd : Module.finrank ℚ L ≤ m ^ 6 := by
    let lab := fun g : AutC => (code g, (⟨u g, mem_grid.mpr (ut g)⟩ : Grid m))
    have identify (g h : AutC) (e : lab g = lab h) : Fixes (g⁻¹*h) L :=
      (fixL _).mpr ⟨det g h (congrArg Prod.fst e),
        (same g h).mpr (congrArg Subtype.val (congrArg Prod.snd e))⟩
    refine (rank L lab identify).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_prod, Grid.card]
    ring
  refine ⟨hL, ?_, Conjectures.Bsd.ClosureShaGaloisOfConj L normalL, lbd, fixL, ?_⟩
  · intro z hz g hg
    exact hg.1 z hz
  · intro g h he
    exact (same g h).mp (((fixL _).mp (OrbitFixerAux.embC_eq.mp he)).2)

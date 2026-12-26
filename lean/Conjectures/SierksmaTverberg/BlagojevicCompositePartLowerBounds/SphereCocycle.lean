import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.BarCocycle
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SphereSpace
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SphereGrid

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Section 4: Unified local primitive, `relCupPatch`, `fixedDCochain`, and `exists_theta_cocycle` -/

private def dSimplexCast {G X : Type*} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (σ : DSimplex G X a) : DSimplex G X b := h ▸ σ

private lemma dSimplexCast_shift {G X : Type*} [AddMonoid G] [TopologicalSpace X] [AddAction G X]
    [ContinuousConstVAdd G X] {a b : ℕ} (h : a = b) (g : G) (σ : DSimplex G X a) :
    dSimplexCast h (dSimplexShift g σ) = dSimplexShift g (dSimplexCast h σ) := by
  subst h; rfl

private lemma dSimplexCast_bar {G X : Type*} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (σ : DSimplex G X a) (i : Fin (b + 1)) :
    (dSimplexCast h σ).1 i = σ.1 ⟨i.val, by omega⟩ := by
  subst h; rfl

private lemma singSimplexIn_dSimplexCast {G X : Type*} [TopologicalSpace X] {U : Set X}
    {a b : ℕ} (h : a = b) {σ : DSimplex G X a} (hS : SingSimplexIn U σ.2) :
    SingSimplexIn U (dSimplexCast h σ).2 := by
  subst h; exact hS

private lemma dCobdry_dSimplexCast {p : ℕ} {G X : Type*} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (φ : DCochain p G X b) (σ : DSimplex G X (a + 1)) :
    dCobdry (fun τ : DSimplex G X a => φ (dSimplexCast h τ)) σ =
      dCobdry φ (dSimplexCast (congrArg (· + 1) h) σ) := by
  subst h; rfl

private lemma dSimplex_cast_trans {G X : Type*} [TopologicalSpace X] {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (σ : DSimplex G X a) :
    h2 ▸ (h1 ▸ σ) = (h1.trans h2) ▸ σ := by
  subst h1; subst h2; rfl

private lemma dSimplex_cast_bar {G X : Type*} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (σ : DSimplex G X a) (i : Fin (b + 1)) :
    (h ▸ σ).1 i = σ.1 ⟨i.val, by omega⟩ := by
  subst h; rfl

private lemma singSimplexIn_cast {G X : Type*} [TopologicalSpace X] {U : Set X} {a b : ℕ}
    (h : a = b) {σ : DSimplex G X a} (hS : SingSimplexIn U σ.2) :
    SingSimplexIn U (h ▸ σ).2 := by
  subst h; exact hS

private lemma barTuple_cast_eq_dSimplex_fst {G X : Type*} [TopologicalSpace X] {a b : ℕ}
    (h : a = b) (σ : DSimplex G X a) : h ▸ σ.1 = (h ▸ σ).1 := by
  subst h; rfl

private lemma dCobdry_cast {p : ℕ} {G X : Type*} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (φ : DCochain p G X b) (σ : DSimplex G X (a + 1)) :
    dCobdry (fun τ : DSimplex G X a => φ (h ▸ τ)) σ =
      dCobdry φ ((congrArg (· + 1) h) ▸ σ) := by
  subst h; rfl

private def factorChar {p α k d : ℕ} [Fact p.Prime] (z : MovingFactorIdx p α k d) : ElemAb p α :=
  halfCharVec z.2.2

private lemma charBarDeg_pos (p : ℕ) : 0 < charBarDeg p := by
  unfold charBarDeg; split_ifs <;> omega

private lemma charBarDeg_sub_add (p : ℕ) : charBarDeg p - 1 + 1 = charBarDeg p := by
  have := charBarDeg_pos p; omega

private lemma charBarDeg_odd_sub {p : ℕ} (hp : p ≠ 2) : charBarDeg p - 1 = 1 := by
  simp [charBarDeg, hp]

private def movingLocalPrimTwo {p α k s d : ℕ} [Fact p.Prime] (h : p = 2)
    (x : MovingFactorIdx p α k d) :
    DCochain p (ElemAb p α) (TargetSphere p α k s d) (charBarDeg p - 1) := by
  subst h
  exact betaTwo (halfCharVec x.2.2) x.1 x.2.1

/-- Unified moving local primitive of degree `charBarDeg p - 1` (`0` for `p = 2`, `1` for odd `p`). -/
def movingLocalPrim {p α k s d : ℕ} [Fact p.Prime]
    (x : MovingFactorIdx p α k d) :
    DCochain p (ElemAb p α) (TargetSphere p α k s d) (charBarDeg p - 1) :=
  if h : p = 2 then
    movingLocalPrimTwo h x
  else
    fun σ => betaOdd h (halfCharVec x.2.2) x.1 x.2.1 (dSimplexCast (charBarDeg_odd_sub h) σ)

/-- Refined moving open sets for a moving factor `x = (b, kappa, chi)`. -/
def movingRefinedOpen {p α k s d : ℕ} [Fact p.Prime]
    (x : MovingFactorIdx p α k d) (idx : Bool × ZMod p) : Set (TargetSphere p α k s d) :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  if p = 2 then
    { y | if idx.1 then 0 < (sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 y).re
          else (sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 y).re < 0 }
  else
    { y | if idx.1 then sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 y ∈ sectorOpenA p idx.2
          else sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 y ∈ sectorOpenB p idx.2 }

lemma isOpen_movingRefinedOpen {p α k s d : ℕ} [Fact p.Prime]
    (x : MovingFactorIdx p α k d) (idx : Bool × ZMod p) :
    IsOpen (movingRefinedOpen (s := s) x idx) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold movingRefinedOpen
  split_ifs
  · exact isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_sphereCharProj _ _ _))
  · exact isOpen_lt
      (Complex.continuous_re.comp (continuous_sphereCharProj _ _ _)) continuous_const
  · exact (isOpen_sectorOpenA p idx.2).preimage (continuous_sphereCharProj _ _ _)
  · exact (isOpen_sectorOpenB p idx.2).preimage (continuous_sphereCharProj _ _ _)

lemma movingLocalPrim_inv {p α k s d : ℕ} [Fact p.Prime]
    (x : MovingFactorIdx p α k d) :
    DCochainInv (movingLocalPrim (s := s) x) := by
  intro g σ
  unfold movingLocalPrim
  by_cases h : p = 2
  · subst h
    simpa [movingLocalPrimTwo, charBarDeg] using betaTwo_inv (halfCharVec x.2.2) x.1 x.2.1 g σ
  · rw [dif_neg h]
    rw [dSimplexCast_shift (charBarDeg_odd_sub h) g σ]
    exact betaOdd_inv (s := s) h (halfCharVec x.2.2) x.1 x.2.1 g
      (dSimplexCast (charBarDeg_odd_sub h) σ)

lemma movingLocalPrim_zero_on_fixed {p α k s d : ℕ} [Fact p.Prime]
    (x : MovingFactorIdx p α k d)
    (σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (charBarDeg p - 1))
    (hfix : ∀ w, (σ.2 w).val ∈ FixedSubspace p α k s d) :
    movingLocalPrim x σ = 0 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold movingLocalPrim
  by_cases h : p = 2
  · subst h
    have hz : sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 (σ.2 (stdVertex 0)) = 0 :=
      sphereCharProj_fixed_eq_zero (halfCharVec_ne_zero x.2.2) x.1 x.2.1 (hfix (stdVertex 0))
    rw [dif_pos rfl]
    change betaTwo (halfCharVec x.2.2) x.1 x.2.1 σ = 0
    simp only [betaTwo]
    exact if_pos hz
  · rw [dif_neg h]
    have hfix1 : ∀ w : StdSimplex 1,
        ((dSimplexCast (charBarDeg_odd_sub h) σ).2 w).val ∈ FixedSubspace p α k s d :=
      fun w => singSimplexIn_dSimplexCast (charBarDeg_odd_sub h)
        (U := { y : TargetSphere p α k s d | y.val ∈ FixedSubspace p α k s d })
        (fun _ ⟨w', hw'⟩ => hw' ▸ hfix w') ⟨w, rfl⟩
    have hz : sphereCharProj (halfCharVec x.2.2) x.1 x.2.1
        ((dSimplexCast (charBarDeg_odd_sub h) σ).2 (stdVertex 0)) = 0 :=
      sphereCharProj_fixed_eq_zero (halfCharVec_ne_zero x.2.2) x.1 x.2.1 (hfix1 (stdVertex 0))
    simp [betaOdd, hz]

lemma movingLocalPrim_cobdry_on_refined {p α k s d : ℕ} [Fact p.Prime]
    (x : MovingFactorIdx p α k d) (idx : Bool × ZMod p)
    (σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (charBarDeg p - 1 + 1))
    (hS : SingSimplexIn (movingRefinedOpen x idx) σ.2) :
    dCobdry (movingLocalPrim x) σ =
      charDCochain (halfCharVec x.2.2) ((charBarDeg_sub_add p) ▸ σ) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases h : p = 2
  · subst h
    have hS' : ∀ w : StdSimplex 1,
        if idx.1 then 0 < (sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 (σ.2 w)).re
        else (sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 (σ.2 w)).re < 0 := by
      intro w
      have hw := hS ⟨w, rfl⟩
      simpa [movingRefinedOpen] using hw
    have hprim : movingLocalPrim (s := s) x = betaTwo (halfCharVec x.2.2) x.1 x.2.1 := by
      funext τ; simp [movingLocalPrim, movingLocalPrimTwo, charBarDeg]
    rw [hprim]
    have hcob := betaTwo_cobdry_on_sign (halfCharVec x.2.2) x.1 x.2.1 idx.1 σ hS'
    simpa [charDCochain, barToDCochain, charBarEval, charBarDeg] using hcob
  · have hprim_eq : movingLocalPrim (s := s) x =
        fun τ => betaOdd h (halfCharVec x.2.2) x.1 x.2.1 (dSimplexCast (charBarDeg_odd_sub h) τ) := by
      funext τ; simp [movingLocalPrim, h]
    rw [hprim_eq, dCobdry_dSimplexCast (charBarDeg_odd_sub h)]
    let τ2 : DSimplex (ElemAb p α) (TargetSphere p α k s d) 2 :=
      dSimplexCast (congrArg (· + 1) (charBarDeg_odd_sub h)) σ
    have hS2 : SingSimplexIn (movingRefinedOpen x idx) τ2.2 :=
      singSimplexIn_dSimplexCast (congrArg (· + 1) (charBarDeg_odd_sub h)) hS
    have hS' :
        (∀ w : StdSimplex 2, sphereCharProj (halfCharVec x.2.2) x.1 x.2.1
          (τ2.2 w) ∈ sectorOpenA p idx.2) ∨
        (∀ w : StdSimplex 2, sphereCharProj (halfCharVec x.2.2) x.1 x.2.1
          (τ2.2 w) ∈ sectorOpenB p idx.2) := by
      cases hb : idx.1
      · right; intro w
        have hw := hS2 ⟨w, rfl⟩
        simpa [movingRefinedOpen, h, hb] using hw
      · left; intro w
        have hw := hS2 ⟨w, rfl⟩
        simpa [movingRefinedOpen, h, hb] using hw
    have hcob := betaOdd_cobdry_on_arc (s := s) h (halfCharVec x.2.2) x.1 x.2.1 idx.2 τ2 hS'
    change dCobdry (betaOdd h (halfCharVec x.2.2) x.1 x.2.1) τ2 = _
    rw [hcob]
    simp only [charDCochain, barToDCochain, charBarEval, dif_neg h]
    congr 1 <;> congr 1 <;>
      (dsimp only [τ2]; rw [dSimplexCast_bar (congrArg (· + 1) (charBarDeg_odd_sub h)),
        dSimplex_cast_bar (charBarDeg_sub_add p)]; rfl)

/-- Recursive `relCupPatch` primitive for a nonempty list `L` of moving factors. -/
private def movingAlphaList {p α k s d : ℕ} [Fact p.Prime] :
    (L : List (MovingFactorIdx p α k d)) → (hL : L ≠ []) →
    DCochain p (ElemAb p α) (TargetSphere p α k s d) (L.length * charBarDeg p - 1)
  | [], hL => (hL rfl).elim
  | [x], _ =>
      fun σ => movingLocalPrim x ((by simp : [x].length * charBarDeg p - 1 = charBarDeg p - 1) ▸ σ)
  | x :: y :: L', _ =>
      have hpos : 0 < charBarDeg p := charBarDeg_pos p
      have hmul : 0 < (y :: L').length * charBarDeg p := Nat.mul_pos (by simp) hpos
      have hr : (charBarDeg p - 1) + 1 = charBarDeg p := charBarDeg_sub_add p
      have hlen_v : ((y :: L').length * charBarDeg p - 1) + 1 =
          ((y :: L').map factorChar).length * charBarDeg p := by
        simp only [List.length_map]; omega
      have htot : (x :: y :: L').length * charBarDeg p - 1 =
          (charBarDeg p - 1) + ((y :: L').length * charBarDeg p - 1) + 1 := by
        have hlen1 : (x :: y :: L').length = (y :: L').length + 1 := rfl
        rw [hlen1, Nat.succ_mul]; omega
      let u : DCochain p (ElemAb p α) (TargetSphere p α k s d) ((charBarDeg p - 1) + 1) :=
        fun σ => charDCochain (halfCharVec x.2.2) (hr ▸ σ)
      let v : DCochain p (ElemAb p α) (TargetSphere p α k s d)
          (((y :: L').length * charBarDeg p - 1) + 1) :=
        fun σ => barToDCochain (eulerBarList ((y :: L').map factorChar)) (hlen_v ▸ σ)
      let α1 := movingLocalPrim (s := s) x
      let α2 := movingAlphaList (y :: L') (List.cons_ne_nil y L')
      fun σ => relCupPatch u v α1 α2 (htot ▸ σ)

private lemma movingAlphaList_props {p α k s d : ℕ} [Fact p.Prime]
    (L : List (MovingFactorIdx p α k d)) (hL : L ≠ []) :
    let m := L.length * charBarDeg p
    have hm : 0 < m := Nat.mul_pos (List.length_pos_of_ne_nil hL) (charBarDeg_pos p)
    DCochainInv (movingAlphaList (s := s) L hL) ∧
    (∀ σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (m - 1),
      (∀ w, (σ.2 w).val ∈ FixedSubspace p α k s d) → movingAlphaList L hL σ = 0) ∧
    (∀ (x : MovingFactorIdx p α k d), x ∈ L → ∀ (idx : Bool × ZMod p)
      (σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (m - 1 + 1)),
      SingSimplexIn (movingRefinedOpen x idx) σ.2 →
      dCobdry (movingAlphaList L hL) σ =
        barToDCochain (eulerBarList (L.map factorChar))
          ((by simp only [List.length_map]; omega : m - 1 + 1 =
            (L.map factorChar).length * charBarDeg p) ▸ σ)) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hm1 : 1 * charBarDeg p = charBarDeg p := one_mul _
      have hdeg : [x].length * charBarDeg p - 1 = charBarDeg p - 1 := by simp
      refine ⟨?_, ?_, ?_⟩
      · intro g σ
        unfold movingAlphaList
        have hcast : ∀ {a b : ℕ} (h : a = b) (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
            h ▸ dSimplexShift g τ = dSimplexShift g (h ▸ τ) := by
          intro a b h τ; subst h; rfl
        rw [hcast]
        exact movingLocalPrim_inv x g _
      · intro σ hfix
        unfold movingAlphaList
        apply movingLocalPrim_zero_on_fixed x
        exact fun w => singSimplexIn_cast hdeg
          (U := { y : TargetSphere p α k s d | y.val ∈ FixedSubspace p α k s d })
          (fun _ ⟨w', hw'⟩ => hw' ▸ hfix w') ⟨w, rfl⟩
      · intro x' hx' idx σ hS
        rcases List.mem_singleton.mp hx' with rfl
        have hcob1 : dCobdry (movingAlphaList (s := s) [x'] (List.cons_ne_nil x' [])) σ =
            dCobdry (movingLocalPrim x') ((congrArg (· + 1) hdeg) ▸ σ) :=
          dCobdry_cast hdeg (movingLocalPrim x') σ
        rw [hcob1]
        have hS1 : SingSimplexIn (movingRefinedOpen x' idx) ((congrArg (· + 1) hdeg) ▸ σ).2 :=
          singSimplexIn_cast (congrArg (· + 1) hdeg) hS
        rw [movingLocalPrim_cobdry_on_refined x' idx _ hS1]
        have hlen : ([x'].map factorChar).length * charBarDeg p = charBarDeg p := by
          simp
        have heq : ∀ (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (charBarDeg p)),
            charDCochain (halfCharVec x'.2.2) τ =
            barToDCochain (eulerBarList ([x'].map factorChar)) (hlen.symm ▸ τ) := by
          intro τ
          simp only [List.map_singleton, factorChar, charDCochain, barToDCochain,
            eulerBarList, barCup, mul_one]
          congr 1
          funext i
          simp only [barFront, dSimplex_cast_bar hlen.symm]
        have htr : ((by have := charBarDeg_pos p; simp only [List.length_map, List.length_singleton, one_mul]; omega :
            [x'].length * charBarDeg p - 1 + 1 =
              ([x'].map factorChar).length * charBarDeg p) ▸ σ) =
            hlen.symm ▸ ((charBarDeg_sub_add p) ▸ ((congrArg (· + 1) hdeg) ▸ σ)) := by
          rw [dSimplex_cast_trans, dSimplex_cast_trans]
        rw [htr, ← heq]
    | cons y L' =>
      obtain ⟨hinv2, hfix2, hcob2⟩ := ih (List.cons_ne_nil y L')
      have hpos : 0 < charBarDeg p := charBarDeg_pos p
      have hmul : 0 < (y :: L').length * charBarDeg p := Nat.mul_pos (by simp) hpos
      have hr : (charBarDeg p - 1) + 1 = charBarDeg p := charBarDeg_sub_add p
      have hlen_v : ((y :: L').length * charBarDeg p - 1) + 1 =
          ((y :: L').map factorChar).length * charBarDeg p := by
        simp only [List.length_map]; omega
      have htot : (x :: y :: L').length * charBarDeg p - 1 =
          (charBarDeg p - 1) + ((y :: L').length * charBarDeg p - 1) + 1 := by
        have hlen1 : (x :: y :: L').length = (y :: L').length + 1 := rfl
        rw [hlen1, Nat.succ_mul]; omega
      let u : DCochain p (ElemAb p α) (TargetSphere p α k s d) ((charBarDeg p - 1) + 1) :=
        fun σ => charDCochain (halfCharVec x.2.2) (hr ▸ σ)
      let v : DCochain p (ElemAb p α) (TargetSphere p α k s d)
          (((y :: L').length * charBarDeg p - 1) + 1) :=
        fun σ => barToDCochain (eulerBarList ((y :: L').map factorChar)) (hlen_v ▸ σ)
      have hu_inv : DCochainInv u := by
        intro g σ
        have hcast : ∀ {a b : ℕ} (h : a = b) (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
            h ▸ dSimplexShift g τ = dSimplexShift g (h ▸ τ) := by
          intro a b h τ; subst h; rfl
        change charDCochain (halfCharVec x.2.2) (hr ▸ dSimplexShift g σ) = _
        rw [hcast hr σ]; exact charDCochain_inv _ g _
      have hv_inv : DCochainInv v := by
        intro g σ
        have hcast : ∀ {a b : ℕ} (h : a = b) (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
            h ▸ dSimplexShift g τ = dSimplexShift g (h ▸ τ) := by
          intro a b h τ; subst h; rfl
        change barToDCochain (eulerBarList ((y :: L').map factorChar))
            (hlen_v ▸ dSimplexShift g σ) = _
        rw [hcast hlen_v σ]
        exact eulerBarList_shift _ g _
      have hu_cl : dCobdry u = 0 := by
        have hcl := charDCochain_closed (X := TargetSphere p α k s d) (halfCharVec x.2.2)
        have hgen : ∀ {a b : ℕ} (h : a = b) (φ : DCochain p (ElemAb p α) (TargetSphere p α k s d) b),
            dCobdry φ = 0 → dCobdry (fun σ : DSimplex _ _ a => φ (h ▸ σ)) = 0 := by
          intro a b h φ h0; subst h; exact h0
        exact hgen hr _ hcl
      have hv_cl : dCobdry v = 0 := by
        have hcl := barToDCochain_eulerBarList_closed (X := TargetSphere p α k s d)
          ((y :: L').map factorChar)
        have hgen : ∀ {a b : ℕ} (h : a = b) (φ : DCochain p (ElemAb p α) (TargetSphere p α k s d) b),
            dCobdry φ = 0 → dCobdry (fun σ : DSimplex _ _ a => φ (h ▸ σ)) = 0 := by
          intro a b h φ h0; subst h; exact h0
        exact hgen hlen_v _ hcl
      refine ⟨?_, ?_, ?_⟩
      · intro g σ
        change relCupPatch u v (movingLocalPrim x) (movingAlphaList (y :: L') _)
            (htot ▸ dSimplexShift g σ) = _
        have hcast : ∀ {a b : ℕ} (h : a = b) (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
            h ▸ dSimplexShift g τ = dSimplexShift g (h ▸ τ) := by
          intro a b h τ; subst h; rfl
        rw [hcast]
        exact relCupPatch_inv hu_inv hv_inv (movingLocalPrim_inv x) hinv2 g _
      · intro σ hfix
        change relCupPatch u v (movingLocalPrim x) (movingAlphaList (y :: L') _) (htot ▸ σ) = 0
        have hfix' : ∀ w, ((htot ▸ σ).2 w).val ∈ FixedSubspace p α k s d :=
          fun w => singSimplexIn_cast htot
            (U := { y : TargetSphere p α k s d | y.val ∈ FixedSubspace p α k s d })
            (fun _ ⟨w', hw'⟩ => hw' ▸ hfix w') ⟨w, rfl⟩
        simp only [relCupPatch, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dCup]
        have h1 : movingLocalPrim x (dFront (charBarDeg p - 1) (by omega) (htot ▸ σ)) = 0 :=
          movingLocalPrim_zero_on_fixed x _ fun w => hfix' _
        have h2 : movingAlphaList (y :: L') (List.cons_ne_nil y L')
            (dBack (charBarDeg p - 1 + 1) ((y :: L').length * charBarDeg p - 1) (by omega) (htot ▸ σ)) = 0 :=
          hfix2 _ fun w => hfix' _
        rw [h1, h2, zero_mul, mul_zero, mul_zero, add_zero]
      · intro x' hx' idx σ hS
        have hcob_cast : dCobdry (movingAlphaList (s := s) (x :: y :: L') (List.cons_ne_nil x _)) σ =
            dCobdry (relCupPatch u v (movingLocalPrim x) (movingAlphaList (y :: L') _))
              ((congrArg (· + 1) htot) ▸ σ) :=
          dCobdry_cast htot (relCupPatch u v (movingLocalPrim x) (movingAlphaList (y :: L') _)) σ
        rw [hcob_cast, dCobdry_relCupPatch u v _ _ hu_cl hv_cl]
        simp only [Pi.sub_apply]
        have hS' : SingSimplexIn (movingRefinedOpen x' idx) ((congrArg (· + 1) htot) ▸ σ).2 :=
          singSimplexIn_cast (congrArg (· + 1) htot) hS
        have hvan : dCup (by omega) (u - dCobdry (movingLocalPrim x))
            (v - dCobdry (movingAlphaList (y :: L') (List.cons_ne_nil y L')))
            ((congrArg (· + 1) htot) ▸ σ) = 0 := by
          simp only [dCup, Pi.sub_apply]
          rcases List.mem_cons.mp hx' with rfl | hmem
          · have hSf : SingSimplexIn (movingRefinedOpen x' idx)
                (dFront (charBarDeg p - 1 + 1) (by omega) ((congrArg (· + 1) htot) ▸ σ)).2 := by
              rintro _ ⟨w, rfl⟩; exact hS' ⟨_, rfl⟩
            have hc1 := movingLocalPrim_cobdry_on_refined x' idx
              (dFront (charBarDeg p - 1 + 1) (by omega) ((congrArg (· + 1) htot) ▸ σ)) hSf
            change (u _ - dCobdry (movingLocalPrim x') _) * _ = 0
            rw [hc1]
            have hu_eq : u (dFront (charBarDeg p - 1 + 1) (by omega) ((congrArg (· + 1) htot) ▸ σ)) =
                charDCochain (halfCharVec x'.2.2) _ := rfl
            rw [hu_eq, sub_self, zero_mul]
          · have hSb : SingSimplexIn (movingRefinedOpen x' idx)
                (dBack (charBarDeg p - 1 + 1) ((y :: L').length * charBarDeg p - 1 + 1)
                  (by omega) ((congrArg (· + 1) htot) ▸ σ)).2 := by
              rintro _ ⟨w, rfl⟩; exact hS' ⟨_, rfl⟩
            have hc2 := hcob2 x' hmem idx _ hSb
            rw [hc2]
            change _ * (v _ - _) = 0
            have hv_eq : v (dBack (charBarDeg p - 1 + 1) ((y :: L').length * charBarDeg p - 1 + 1)
                (by omega) ((congrArg (· + 1) htot) ▸ σ)) =
                barToDCochain (eulerBarList ((y :: L').map factorChar)) _ := rfl
            rw [hv_eq, sub_self, mul_zero]
        rw [hvan, sub_zero]
        -- Match `dCup u v` with `eulerBarList` on `(x :: y :: L').map ...`:
        simp only [dCup, u, v, charDCochain, barToDCochain, List.map_cons, eulerBarList, barCup]
        have hlen_all : (x :: y :: L').length * charBarDeg p - 1 + 1 =
            ((x :: y :: L').map factorChar).length * charBarDeg p := by
          have hlen1 : (x :: y :: L').length = (y :: L').length + 1 := rfl
          simp only [List.length_map]; rw [hlen1, Nat.succ_mul]; omega
        congr 1
        · congr 1
          funext i
          simp only [dSimplex_cast_bar hr, dFront, barFront,
            dSimplex_cast_bar (congrArg (· + 1) htot), dSimplex_cast_bar hlen_all]
        · congr 1
          funext i
          simp only [dSimplex_cast_bar hlen_v, dBack, barBack,
            dSimplex_cast_bar (congrArg (· + 1) htot), dSimplex_cast_bar hlen_all]
          exact congrArg σ.1 (Fin.ext (by dsimp only; omega))

/-- Main Theorem 1 of `SphereCocycle`: existence of Lebesgue `eta > 0` and equivariant Poincare dual `Theta`. -/
theorem exists_theta_cocycle {p α k s d : ℕ} [Fact p.Prime]
    (hα : 1 ≤ α) (hk : 1 ≤ k) (hks : 2 ≤ k + s) :
    ∃ (η : ℝ) (Θ : DCochain p (ElemAb p α) (TargetSphere p α k s d)
        (movingDim p α k d + (fixedDim k s d - 1))),
      0 < η ∧
      DCochainInv Θ ∧
      (∀ σ : DSimplex (ElemAb p α) (TargetSphere p α k s d)
          (movingDim p α k d + (fixedDim k s d - 1) + 1),
        SingSimplexSmall η σ.2 → dCobdry Θ σ = 0) ∧
      (∀ σ : DSimplex (ElemAb p α) (TargetSphere p α k s d)
          (movingDim p α k d + (fixedDim k s d - 1)),
        (∀ w, σ.2 w ∈ { y : TargetSphere p α k s d | y.val ∈ FixedSubspace p α k s d }) →
        Θ σ = dCup rfl
          (eulerDCochain (p := p) (α := α) (k := k) (d := d))
          (fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks) σ) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let MList : List (MovingFactorIdx p α k d) :=
    (Finset.univ : Finset (MovingFactorIdx p α k d)).toList
  have hMList_len : MList.length * charBarDeg p = movingDim p α k d := by
    have hmap : MList.map (fun x => halfCharVec x.2.2) = movingFactorList p α k d := rfl
    rw [← List.length_map (f := fun x : MovingFactorIdx p α k d => halfCharVec x.2.2), hmap]
    exact movingFactorList_length_mul
  have hM_pos : 0 < movingDim p α k d := by
    unfold movingDim
    have hpa : 1 < p ^ α := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos d)
  have hMList_ne : MList ≠ [] := by
    intro h0
    rw [h0, List.length_nil, zero_mul] at hMList_len
    omega
  -- Construct global `alpha` on `movingDim - 1`:
  obtain ⟨hα_inv, hα_fix, hα_cob⟩ := movingAlphaList_props (s := s) MList hMList_ne
  let α_glob : DCochain p (ElemAb p α) (TargetSphere p α k s d) (movingDim p α k d - 1) :=
    fun σ => movingAlphaList MList hMList_ne (congrArg (· - 1) hMList_len.symm ▸ σ)
  have hα_glob_inv : DCochainInv α_glob := by
    intro g σ
    have hcast : ∀ {a b : ℕ} (h : a = b) (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
        h ▸ dSimplexShift g τ = dSimplexShift g (h ▸ τ) := by intro a b h τ; subst h; rfl
    change movingAlphaList MList hMList_ne (congrArg (· - 1) hMList_len.symm ▸ dSimplexShift g σ) = _
    rw [hcast]
    exact hα_inv g _
  -- Build the finite open cover of compact `TargetSphere`:
  let CoverIdx := (MovingFactorIdx p α k d × (Bool × ZMod p)) ⊕ (Fin (fixedDim k s d) × Bool)
  let cover : CoverIdx → Set (TargetSphere p α k s d)
    | Sum.inl (x, idx) => movingRefinedOpen x idx
    | Sum.inr (i, sgn) => fixedSignOpen hks i sgn
  have hopen : ∀ j : CoverIdx, IsOpen (cover j) := by
    rintro (⟨x, idx⟩ | ⟨i, sgn⟩)
    · exact isOpen_movingRefinedOpen x idx
    · exact isOpen_fixedSignOpen hks i sgn
  have hcov : (⋃ j : CoverIdx, cover j) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hfix : y.val ∈ FixedSubspace p α k s d
    · have hne0 : fixedCoord p α k s d hks y ≠ 0 := by
        intro h0
        have hp0 : fixedProj p α k s d y.val = 0 := (fixedCoord_eq_zero_iff hks y).mp h0
        have hy0 : y.val = 0 := by
          rw [← fixedProj_eq_self hfix, hp0]; rfl
        have hn := y.property
        rw [hy0] at hn
        simp at hn
      obtain ⟨i, hi⟩ : ∃ i, fixedCoord p α k s d hks y i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hne0 (funext hall)
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact ⟨Sum.inr (i, false), hlt⟩
      · exact ⟨Sum.inr (i, true), hgt⟩
    · obtain ⟨x, hx⟩ := exists_movingFactor_proj_ne_zero hfix
      by_cases hp2 : p = 2
      · subst hp2
        have hre : (sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 y).re ≠ 0 := fun h =>
          hx (Complex.ext h (sphereCharProj_two_im _ _ _ _))
        rcases lt_or_gt_of_ne hre with hlt | hgt
        · exact ⟨Sum.inl (x, (false, 0)), by simpa [cover, movingRefinedOpen] using hlt⟩
        · exact ⟨Sum.inl (x, (true, 0)), by simpa [cover, movingRefinedOpen] using hgt⟩
      · obtain ⟨_, hsec⟩ := existsUnique_inHalfOpenSector hp2 hx
        rcases hsec with ⟨sec, hA⟩ | ⟨sec, hB⟩
        · exact ⟨Sum.inl (x, (true, sec)), by simpa [cover, movingRefinedOpen, hp2] using hA⟩
        · exact ⟨Sum.inl (x, (false, sec)), by simpa [cover, movingRefinedOpen, hp2] using hB⟩
  obtain ⟨η, hη, hleb⟩ := CompactSpace.lebesgue_number_lemma cover hopen hcov
  -- Define `u_corr := u_mov - dCobdry alpha_glob` and `Theta := dCup rfl u_corr fixedDCochain`:
  have hm_eq : movingDim p α k d - 1 + 1 = movingDim p α k d := by omega
  let dα : DCochain p (ElemAb p α) (TargetSphere p α k s d) (movingDim p α k d) :=
    fun σ => dCobdry α_glob (hm_eq.symm ▸ σ)
  let u_corr : DCochain p (ElemAb p α) (TargetSphere p α k s d) (movingDim p α k d) :=
    eulerDCochain - dα
  have hdα_inv : DCochainInv dα := by
    intro g σ
    have hcast : ∀ {a b : ℕ} (h : a = b) (τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
        h ▸ dSimplexShift g τ = dSimplexShift g (h ▸ τ) := by intro a b h τ; subst h; rfl
    change dCobdry α_glob (hm_eq.symm ▸ dSimplexShift g σ) = _
    rw [hcast]; exact dCobdry_inv hα_glob_inv g _
  have hu_corr_inv : DCochainInv u_corr := fun g σ => by
    simp only [u_corr, Pi.sub_apply, eulerDCochain_inv g σ, hdα_inv g σ]
  have hdα_cl : dCobdry dα = 0 := by
    have hgen : ∀ {a b : ℕ} (h : a = b) (φ : DCochain p (ElemAb p α) (TargetSphere p α k s d) b),
        dCobdry φ = 0 → dCobdry (fun σ : DSimplex _ _ a => φ (h ▸ σ)) = 0 := by
      intro a b h φ h0; subst h; exact h0
    exact hgen hm_eq.symm (dCobdry α_glob) (dCobdry_comp α_glob)
  have hu_corr_cl : dCobdry u_corr = 0 := by
    funext σ
    have hsub : dCobdry (eulerDCochain - dα) σ = dCobdry eulerDCochain σ - dCobdry dα σ := by
      simp [dCobdry, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, eulerDCochain_closed, hdα_cl]
    simp
  let Θ : DCochain p (ElemAb p α) (TargetSphere p α k s d)
      (movingDim p α k d + (fixedDim k s d - 1)) :=
    dCup rfl u_corr (fixedDCochain hks)
  refine ⟨η, Θ, hη, dCup_inv rfl hu_corr_inv (fixedDCochain_inv hks), ?_, ?_⟩
  · -- Closed on every `eta`-small simplex:
    intro σ hsmall
    have hdiam : Metric.diam (Set.range σ.2) ≤ η := by
      apply Metric.diam_le_of_forall_dist_le hη.le
      rintro _ ⟨w1, rfl⟩ _ ⟨w2, rfl⟩
      exact (hsmall w1 w2).le
    have hne : (Set.range σ.2).Nonempty := ⟨σ.2 (stdVertex 0), ⟨stdVertex 0, rfl⟩⟩
    obtain ⟨j, hj⟩ := hleb (Set.range σ.2) hne hdiam
    simp only [Θ]
    rw [dCobdry_dCup, hu_corr_cl]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dCup, Pi.zero_apply, zero_mul, zero_add]
    cases j with
    | inl p' =>
      rcases p' with ⟨x, idx⟩
      have hSf : SingSimplexIn (movingRefinedOpen x idx)
          (dFront (movingDim p α k d) (by omega) σ).2 := by
        rintro _ ⟨w, rfl⟩; exact hj ⟨_, rfl⟩
      -- Show `u_corr (dFront _ σ) = 0`:
      have hzero : u_corr (dFront (movingDim p α k d) (by omega) σ) = 0 := by
        simp only [u_corr, Pi.sub_apply, dα]
        have hstep : dCobdry α_glob (hm_eq.symm ▸ dFront (movingDim p α k d) (by omega) σ) =
            dCobdry (movingAlphaList MList hMList_ne)
              ((show movingDim p α k d = MList.length * charBarDeg p - 1 + 1 by omega) ▸
                dFront (movingDim p α k d) (by omega) σ) := by
          let τ := dFront (movingDim p α k d) (by omega) σ
          change dCobdry α_glob (hm_eq.symm ▸ τ) = _
          rw [dCobdry_cast (congrArg (· - 1) hMList_len.symm)]
          congr 1
          rw [dSimplex_cast_trans]
        rw [hstep]
        have hxmem : x ∈ MList := Finset.mem_toList.mpr (Finset.mem_univ x)
        have hSf' : SingSimplexIn (movingRefinedOpen x idx)
            ((show movingDim p α k d = MList.length * charBarDeg p - 1 + 1 by omega) ▸
              dFront (movingDim p α k d) (by omega) σ).2 :=
          singSimplexIn_cast _ hSf
        rw [hα_cob x hxmem idx _ hSf']
        have heq_u : eulerDCochain (dFront (movingDim p α k d) (by omega) σ) =
            barToDCochain (eulerBarList (MList.map factorChar))
              ((by simp [List.length_map]; omega : MList.length * charBarDeg p - 1 + 1 =
                (MList.map factorChar).length * charBarDeg p) ▸
                ((show movingDim p α k d = MList.length * charBarDeg p - 1 + 1 by omega) ▸
                  dFront (movingDim p α k d) (by omega) σ)) := by
          simp only [eulerDCochain, barToDCochain, eulerBarEval]
          rw [dSimplex_cast_trans, barTuple_cast_eq_dSimplex_fst]
          rfl
        rw [heq_u, sub_self]
      rw [hzero, zero_mul, mul_zero]
    | inr p' =>
      rcases p' with ⟨i, sgn⟩
      have hSb : SingSimplexIn (fixedSignOpen hks i sgn)
          (dBack (movingDim p α k d) (fixedDim k s d - 1 + 1) (by omega) σ).2 := by
        rintro _ ⟨w, rfl⟩; exact hj ⟨_, rfl⟩
      rw [dCobdry_fixedDCochain_on_signOpen hks i sgn _ hSb, mul_zero, mul_zero]
  · -- Restriction to `FixedSubspace`: `alpha_glob = 0` on all faces, hence `dalpha = 0`!
    intro σ hfix
    simp only [Θ, dCup, u_corr, Pi.sub_apply]
    congr 1
    have hd0 : dα (dFront (movingDim p α k d) (by omega) σ) = 0 := by
      simp only [dα, dCobdry]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : α_glob (dFace i (hm_eq.symm ▸ dFront (movingDim p α k d) (by omega) σ)) = 0 := by
        apply hα_fix
        intro w
        have hfix' : ∀ w', ((dFront (movingDim p α k d) (by omega) σ).2 w').val ∈
            FixedSubspace p α k s d := fun w' => hfix _
        generalize dFront (movingDim p α k d) (by omega) σ = τ at hfix' ⊢
        have hcast_f : ∀ {a b : ℕ} (h : a = b) (x' : DSimplex (ElemAb p α) (TargetSphere p α k s d) a),
            (∀ w', (x'.2 w').val ∈ FixedSubspace p α k s d) →
            ∀ w', ((h ▸ x').2 w').val ∈ FixedSubspace p α k s d := by
          intro a b h x' hx' w'; subst h; exact hx' w'
        have hf1 := hcast_f hm_eq.symm τ hfix'
        have hf2 : ∀ w', ((dFace i (hm_eq.symm ▸ τ)).2 w').val ∈ FixedSubspace p α k s d :=
          fun w' => hf1 _
        exact hcast_f (congrArg (· - 1) hMList_len.symm) _ hf2 w
      rw [h0, mul_zero]
    rw [hd0, sub_zero]


end BlagojevicTverberg
end

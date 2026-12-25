module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.GNonnegSSup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section polynomialGNonneg
variable (F : TensorValuation P) (y : V → P)

theorem polynomialInProof_71 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (labelledTensor (tensorKroneckerProduct T (equalityTensor (A := M) S)) y) =
      F.val (labelledTensor T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (neIffArbitrary S), F.logCard_2]

def polynomialGNonneg : GNonnegMonoGNonnegData V where
  val T := F.val (labelledTensor T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.valueNonneg_17 _
  subalgebraBound_2 _ := F.isEmptyOrNonemptyZeroDivLe (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.finrankBound h0
  leAntisymmKerEq hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.infinitePlaceLeLogHeight T y h h0
  valueNonnegPolynomialLe h _ := F.valueNonnegPolynomialLe h y
  unit := polynomialInProof_71 F y

@[simp] theorem polynomialGNonnegEqPolynomial (T : (∀ v, X v) → ℚ) : (polynomialGNonneg F y).val T = F.val (labelledTensor T y) := rfl
@[simp] theorem polynomialGNonnegIdentity : (polynomialGNonneg F y).G = F.g y := rfl
@[simp] theorem polynomialGNonnegIdentity_3 (S : Finset V) : (polynomialGNonneg F y).g S = F.g fun v : S => y v := rfl
end polynomialGNonneg

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem addLeSSup (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : zMemRange c T n τ ≠ 0) :
    φ.val (zMemRange c T n τ) + gNonneg β τ ≤ n * φ.sSupInProof_2 T fun v a => β v (c v a) :=
  φ.addLeMul_5 ((PolynomialCondition.reflImpl _ _).zMemRange c β) h

theorem sSupIdentity_2 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.sSupInProof_2 T 0 = φ.val T := by
  refine le_antisymm (φ.sBound_5 h0 fun n τ h => by simpa [gNonneg] using φ.mulBoundInProof_107 h) ?_
  simpa using φ.addLeMul_3 (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [tensorPower]) (by simp) (by simp) h0

theorem sSupBound_3 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt maxAbsoluteValue : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, maxAbsoluteValue v (x v) + c) : φ.sSupInProof_2 T wt ≤ φ.sSupInProof_2 T maxAbsoluteValue + c := by
  refine φ.sBound_5 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : gNonneg wt τ ≤ gNonneg maxAbsoluteValue τ + n * c := by
    rw [sumIdentity_38 wt (finProdFinEquivEq hz), sumIdentity_38 maxAbsoluteValue (finProdFinEquivEq hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => maxAbsoluteValue v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (valueNeZero_54 hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.addLeSSup (fun _ a => a) maxAbsoluteValue T n τ hp]

private theorem sSupBound_17 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : PolynomialCondition S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt := by
  refine φ.sBound_5 h0 fun n τ hp => φ.addLeMul_5 (PolynomialCondition.zMemRange (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.finrankEqSubmodule n

theorem sSupBound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = applyTensorMaps (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt :=
  φ.sSupBound_17 (.logIdentity_26 A h hw) h0

theorem sSupBound_4 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt :=
  φ.sSupBound_17 ⟨A, e, h, hw⟩ h0

theorem sSupBound_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt :=
  φ.sSupBound_17 ((PolynomialCondition.reflImpl _ _).comapSubmodule f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem sSupBound_12 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.sSupInProof_2 (tensorKroneckerProduct S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.sSupInProof_2 S ws + φ.sSupInProof_2 T wt := by
  refine φ.sBound_5 (valueNeZero_9 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := finProdFinEquivEq hz
  set τ : ∀ v, X v → ℕ := fun v => logLeFinrank Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => logLeFinrank Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, logLeFinrank (fun a => a) (x v) = σ v) :
      zMemRange (fun _ a => a) (tensorKroneckerProduct S T) n σ x =
        zMemRange (fun _ a => a) S n τ (fun v i => (x v i).1) * zMemRange (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [iteEqLeftEq _ _ hx, iteEqLeftEq, iteEqLeftEq]
    · exact prod_mul_distrib
    · exact fun v => keySumIdentityEq Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => keySumIdentityEq Prod.fst ((hx v).trans (hσ v).symm)
  have hNeInProof := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : zMemRange (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, hNeInProof.1⟩
  have h2 : zMemRange (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, hNeInProof.2⟩
  have hres : MaxCondition (zMemRange (fun _ a => a) (tensorKroneckerProduct S T) n σ)
      (tensorKroneckerProduct (zMemRange (fun _ a => a) S n τ) (zMemRange (fun _ a => a) T n τ')) :=
    notForallProdEqZero (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => logLeFinrank (fun a => a) a = σ v) hsplit
      fun _ => valueEqZero_70 _ _
  have hvImpl := (φ.mono hres hp).trans (φ.leAntisymmKerEq h1 h2)
  have hw : gNonneg (fun v a => ws v a.1 + wt v a.2) σ = gNonneg ws τ + gNonneg wt τ' := by
    rw [sumIdentity_38 _ hσ, sumIdentity_38 ws (finProdFinEquivEq hNeInProof.1), sumIdentity_38 wt (finProdFinEquivEq hNeInProof.2)]
    simp only [sum_add_distrib]
  linarith [φ.addLeSSup (fun _ a => a) ws S n τ h1, φ.addLeSSup (fun _ a => a) wt T n τ' h2]

theorem sSupIdentity_3 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.sSupInProof_2 (tensorPower n T) (fun v a => ∑ i, wt v (a i)) = n * φ.sSupInProof_2 T wt := by
  refine le_antisymm (φ.sBound_5 (valueNeZero_8 h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.addLeMul_5 (PolynomialCondition.zMemRange (fun _ a => a) _ ?_) hp
    exact (PolynomialCondition.reflImpl _ _).comapSubmodule (fun v => matrixInProof_137 (X v) m n) (fun _ _ => True) (fun z _ => (matrixIdentity_246 T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (matrixEqSum_6 (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.sSupIdentity_2 (valueNeZero_8 h0 0)
      rw [φ.valueEqZero_222] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.sBound_5 h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.addLeMul_3 (fun _ a j i => a i j) (fun v a => ∀ i, logLeFinrank (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (valueNeZero_8 hp n)
    · exact (prod_congr rfl fun i _ => iteEqLeftEq _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (valueEqZero_70 _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * gNonneg wt τ = ∑ _i : Fin n, gNonneg wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => sumIdentity_38 wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem sSupBound_7 (ψ : GNonnegMonoGNonnegData V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
      φ.val (zMemRange (fun _ a => a) T n τ) ≤ ψ.val (zMemRange (fun _ a => a) T n τ)) :
    φ.sSupInProof_2 T wt ≤ ψ.sSupInProof_2 T wt :=
  φ.sBound_5 h0 fun n τ hp => by linarith [h n τ hp, ψ.addLeSSup (fun _ a => a) wt T n τ hp]

private theorem sSupBound_15 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.sSupInProof_2 (integralInProof fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.sSupInProof_2 (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (integralInProof fun i => T (u i)) ≠ 0 := integralNeZero hu
    have h1 : (integralInProof fun i => T (u i)) = tensorPower 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [integralInProof, tensorPower]
    have h2 := φ.sSupIdentity_2 h0
    rw [h1, φ.valueEqZero_222] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.sSupBound_12 (hu 0) (integralNeZero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.sSupBound_2 (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (integralNeZero hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem addLeSSup_3 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      zMemRange (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + gNonneg wt τ ≤ ∑ i, φ.sSupInProof_2 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, logLeFinrank (fun a => a) (z v) = τ v then integralInProof (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [iteEqLeftEq _ _ hz, tensorPower, integralInProof, Finset.sum_apply, Fintype.prod_sum]
    · simp [valueEqZero_70 _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [integralInProof, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.sSupBound_15 T wt u hT)⟩
    rw [← one_mul (φ.sSupInProof_2 _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.addLeMul_3 (fun _ a _ => a) (fun v a => logLeFinrank (fun a => a) a = τ v)
      (fun x hx => by simp [tensorPower, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [sumIdentity_38 wt hx]) hu

theorem sSupLeLog_2 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.sSupInProof_2 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.sSupInProof_2 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.sBound_5 hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.addLeSSup_3 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - gNonneg wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.sSupInProof_2 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem sumLeLog_8 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem sSupLeLog {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.sSupInProof_2 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.sSupInProof_2 (T m) wt / G)) := by
  classical
  refine LogCondition_17.sBound_5 (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.addLeSSup_3 T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.sumLeLog_8 W (K := M → Fin (n + 1)) (fun u m => ⟨logLeFinrank (fun a => a) u m, addStrictBound_3 ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.sSupInProof_2 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.sSupInProof_2 (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : logLeFinrank (fun a => a) u = logLeFinrank (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sumIdentity_28 (fun a => a) u fun m => φ.sSupInProof_2 (T m) wt,
      sumIdentity_28 (fun a => a) u' fun m => φ.sSupInProof_2 (T m) wt, hc]

theorem expDistinct {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.sSupInProof_2 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.sSupInProof_2 (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.sSupLeLog (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.sSupInProof_2 (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem coeffDistinct (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, zMemRange c T n τ ≠ 0 ∧ n * (φ.sSupInProof_2 T fun v a => β v (c v a)) ≤ φ.val (zMemRange c T n τ) + gNonneg β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), zMemRange c T n (fun v l => τ v l) ≠ 0 := logEqNegMulLog c T n ▸ valueNeZero_8 h0 n
  obtain ⟨τ₀, -, isSymmInProof_32⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => zMemRange c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (zMemRange c T n fun v l => τ v l) + gNonneg β fun v l => τ v l) ⟨τ₀, by simpa using isSymmInProof_32⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.sSupIdentity_3 h0, ← addEqCard, ← logEqNegMulLog c T n]
  refine φ.sSupLeLog_2 _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.sSupIdentity_2 hσ]
  exact φ.sSupBound_3 hσ fun z hz => by simp [sumIdentity_38 β (finProdFinEquivEq hz)]

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization

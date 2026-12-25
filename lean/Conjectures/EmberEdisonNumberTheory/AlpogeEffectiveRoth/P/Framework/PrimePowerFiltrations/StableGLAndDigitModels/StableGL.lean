module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ArithmeticAction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SecEnd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Induction

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

section Digits
variable (p : ℕ)
def lowDigits (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def digitAt (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def down (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem polynomialIdentityEqZMod_7 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    lowDigits p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [lowDigits, ZMod.natCast_val, ZMod.castHom_apply]
private theorem aIdentity : 0 < p := (Fact.out : p.Prime).pos
private theorem polynomialIdentityEqV {j n : ℕ} (h : j ≤ n) (v : ℕ) : lowDigits p j (v : ZMod (p ^ n)) = v := by
  rw [polynomialIdentityEqZMod_7 h, map_natCast]
private theorem redIdentity_9 (j : ℕ) {q : ℕ} (x : ZMod q) : (lowDigits p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem zModEqPow_13 (i : ℕ) {q : ℕ} (x : ZMod q) : (digitAt p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem zModValCastOfLtEq (j : ℕ) (x : ZMod (p ^ (j + 1))) : (down p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem zModIdentity_26 {i n : ℕ} (h : i < n) (v : ℕ) : digitAt p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [digitAt, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem zModIdentity_238 (j v : ℕ) : down p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [down, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def zMod_112 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem zModIdentity_8 {n : ℕ} (x : ZMod (p ^ (n + 1))) : digitAt p 0 x = zMod_112 p n x := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.natCast_val, zMod_112, ZMod.castHom_apply]
private theorem cardOfBijectiveCardCongrGt {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : SubmoduleCondition_3 f) : SubmoduleCondition_3 fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem injectiveGtZMod_13 (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (digitAt p 0 x, down p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [zModEqPow_13, zModValCastOfLtEq, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem polynomialIdentityIdentity_2 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : lowDigits p j (x + y) = lowDigits p j x + lowDigits p j y := by
  rw [polynomialIdentityEqZMod_7 h, polynomialIdentityEqZMod_7 h, polynomialIdentityEqZMod_7 h, map_add]
theorem polynomialIdentityIdentity {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : lowDigits p j (x * y) = lowDigits p j x * lowDigits p j y := by
  rw [polynomialIdentityEqZMod_7 h, polynomialIdentityEqZMod_7 h, polynomialIdentityEqZMod_7 h, map_mul]
theorem polynomialIdentityEqZMod {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    lowDigits p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := polynomialIdentityEqZMod_7 h x
theorem polynomialIdentityEqX {n : ℕ} (x : ZMod (p ^ n)) : lowDigits p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem polynomialIdentityIdentity_5 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : lowDigits p i (lowDigits p j x) = lowDigits p i x :=
  polynomialIdentityEqV h _
theorem polynomialIdentityIffCoeff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    lowDigits p j x = lowDigits p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [polynomialIdentityEqZMod_7 h, polynomialIdentityEqZMod_7 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← polynomialIdentityEqZMod_7 h, lowDigits, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem isUnitPolynomialIdentity {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (lowDigits p j x) := by
  rw [polynomialIdentityEqZMod_7 h]
  exact hx.map _
theorem isUnitIffZMod {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ digitAt p 0 x ≠ 0 := by
  rw [digitAt, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem zModIdentity_7 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : digitAt p i (lowDigits p j x) = digitAt p i x :=
  zModIdentity_26 h _
theorem zModIdentity_27 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : digitAt p i (down p j x) = digitAt p (i + 1) x := by
  rw [digitAt, zModValCastOfLtEq, Nat.div_div_eq_div_mul, ← pow_succ', digitAt]
theorem zModIdentity_5 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : digitAt p 0 (x + y) = digitAt p 0 x + digitAt p 0 y := by
  simp only [zModIdentity_8, map_add]
theorem zModIdentity_6 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : digitAt p 0 (x * y) = digitAt p 0 x * digitAt p 0 y := by
  simp only [zModIdentity_8, map_mul]
theorem polynomialIdentityZMod {j n : ℕ} (h : j ≤ n) : SubmoduleCondition_3 (lowDigits p j : ZMod (p ^ n) → _) := by
  rw [funext (polynomialIdentityEqZMod_7 h)]
  exact cardEqFintypeCardCardSubtype (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem injectiveGtZMod_10 (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => digitAt p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => injectiveGtZMod_13 n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [zModIdentity_27, Fin.val_succ] using congrFun h i.succ
private theorem bijectiveGtZMod_11 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => digitAt p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injectiveGtZMod_10 n, by simp⟩
private theorem bijectiveGtZMod_9 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (digitAt p 0 x, down p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injectiveGtZMod_13 j, by simp [pow_succ']⟩
theorem zModZMod {i n : ℕ} (h : i < n) : SubmoduleCondition_3 (digitAt p i : ZMod (p ^ n) → _) :=
  (cardOfBijectiveCardCongrGt (bijectiveGtZMod_11 n)
    (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem addMonoidHomZMod (j : ℕ) : SubmoduleCondition_3 (down p j) :=
  (cardOfBijectiveCardCongrGt (bijectiveGtZMod_9 j)
    (cardEqFintypeCardCardSubtype (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem bijectiveGtZMod (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => digitAt p i x :=
  bijectiveGtZMod_11 n
theorem bijectiveGtZMod_2 (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (digitAt p 0 x, down p j x) :=
  bijectiveGtZMod_9 j
theorem zModIdentity_20 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down p j (x + y) = down p j x + down p j y + κ (digitAt p 0 x) (digitAt p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, zModIdentity_238, split, Nat.mul_add_div aIdentity]
  simp [down, zModEqPow_13]
theorem zModEqPolynomialIdentity (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    down p j (β * x) = lowDigits p j β * down p j x + κ (digitAt p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, zModIdentity_238, split, Nat.mul_add_div aIdentity, Nat.cast_add, Nat.cast_mul]
  simp only [lowDigits, down, zModEqPow_13, pow_zero, Nat.div_one]
theorem addEqZMod (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    down p j (x + up p j y) = down p j x + y ∧ digitAt p 0 (x + up p j y) = digitAt p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, zModIdentity_238, Nat.add_mul_div_left _ _ aIdentity, Nat.cast_add, ZMod.natCast_zmod_val, down]
  · rw [cast, zModIdentity_26 j.succ_pos]
    simp [digitAt]
theorem polynomialIdentityEqMul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (lowDigits p j x) = p * x := by
  rw [up, redIdentity_9, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem zModIdentity_55 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      digitAt p i (∑ α, a α * x α) = ∑ α, digitAt p 0 (a α) * digitAt p i (x α) + κ fun α => lowDigits p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, zModIdentity_26 hi, split, Nat.mul_add_div (pow_pos aIdentity i), Nat.cast_add, Nat.cast_sum]
  simp only [redIdentity_9, digitAt, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section SubgroupCoreConditionCondition
def stableGL (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def stableGL.ActsBelow {R : Type} [CommRing R] (g : stableGL R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem stableGL.atTopSubgroup {R : Type} [CommRing R] (g : stableGL R) : ∀ᶠ n in atTop, stableGL.ActsBelow g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n signIdentity factorialBound
  refine ⟨fun l hl => hN l (signIdentity.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with isOpenMemTarget | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 isOpenMemTarget, hk⟩)).trans_lt factorialBound
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def linearForm (a : ℕ →₀ ZMod q) : MixedSampleSpace → ZMod q := fun ω => a.sum fun l c => c * coordVar q (ι l) ω
def coordIndices (n : ℕ) : Finset MixedAlphabetIndex := (Finset.range n).image fun l => coordIndex q (ι l)
private theorem renamingArithmeticAction_2 (hq : 2 ≤ q) {g : stableGL (ZMod q)} {n : ℕ} (h : stableGL.ActsBelow g n) :
    Renaming (SymmCompCompSymmTheory.arithmeticActionImpl ι hq g.1) (coordIndices q ι n) :=
  SymmCompCompSymmTheory.renamingGt_2 ι hq (SymmCompCompSymmTheory.arithmeticActionIdentity_71 ι hq g.1) (fun ω _ => SymmCompCompSymmTheory.arithmeticActionIdentity_67 ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem existsSubgroupZMod_2 : ∃ ρ : stableGL (ZMod q) →* mixedRenamingGroup, 2 ≤ q → ∀ g, (∀ a, moveVar (ρ g) (linearForm q ι a) = linearForm q ι (g.1 a)) ∧
    ∀ n, stableGL.ActsBelow g n → Renaming (ρ g).1 (coordIndices q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((SymmCompCompSymmTheory.arithmeticActionImpl ι hq).comp (stableGL (ZMod q)).subtype).codRestrict (renamingGroup MixedAlphabetIndex) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => SymmCompCompSymmTheory.arithmeticActionIdentity_71 ι hq g.1 ω a, fun n => renamingArithmeticAction_2 q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (stableGL.atTopSubgroup g).exists
    exact ⟨_, renamingArithmeticAction_2 q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def stableGLToRenaming : stableGL (ZMod q) →* mixedRenamingGroup := (existsSubgroupZMod_2 q ι).choose
variable {q}
theorem matrixZModIdentity_2 (hq : 2 ≤ q) (g : stableGL (ZMod q)) (a) : moveVar (stableGLToRenaming q ι g) (linearForm q ι a) = linearForm q ι (g.1 a) :=
  ((existsSubgroupZMod_2 q ι).choose_spec hq g).1 a
theorem renamingMatrixZMod (hq : 2 ≤ q) {g : stableGL (ZMod q)} {n} (h : stableGL.ActsBelow g n) : Renaming (stableGLToRenaming q ι g).1 (coordIndices q ι n) :=
  ((existsSubgroupZMod_2 q ι).choose_spec hq g).2 n h
theorem finsuppEqCoord (l : ℕ) : linearForm q ι (Finsupp.single l 1) = coordVar q (ι l) :=
  funext fun ω => SymmCompCompSymmTheory.singleEqCoord ι ω l
theorem formEqSym (a b) : linearForm q ι (a + b) = fun ω => linearForm q ι a ω + linearForm q ι b ω :=
  funext fun ω => (SymmCompCompSymmTheory.ev q ι ω).map_add a b
theorem mulEqMvPolynomial (c : ZMod q) (a) : linearForm q ι (c • a) = fun ω => c * linearForm q ι a ω :=
  funext fun ω => (SymmCompCompSymmTheory.ev q ι ω).map_smul c a
theorem dependsOnRangeImage {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (linearForm q ι a) (coordIndices q ι n : Set MixedAlphabetIndex) :=
  fun _ _ agree => SymmCompCompSymmTheory.evalIdentity_5 ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem rangeImageGtCoord (hq : 2 ≤ q) (n : ℕ) : (FamElimInrDepNilData.cardLeMul (coordIndices q ι n)).Is fun ω (l : Fin n) => coordVar q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (SymmCompCompSymmTheory.coordIff hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (SymmCompCompSymmTheory.coordIff hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem renamingGt (hq : 2 ≤ q) {g : stableGL (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (stableGLToRenaming q ι g).1 (s.image (fun l => coordIndex q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => coordIndex q (ι l)) := by
  obtain ⟨n, hn⟩ := (stableGL.atTopSubgroup g).exists
  rw [← Finset.image_union]
  refine SymmCompCompSymmTheory.renamingGt_2 ι hq (fun ω a => congrFun (matrixZModIdentity_2 ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((renamingMatrixZMod ι hq hn).fderivIdentity.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def reduceModP (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (digitAt p 0) (by simp [digitAt])
private theorem zModIdentity_352 (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduceModP a = SymmCompCompSymmTheory.grpOver (zMod_112 p n) a :=
  Finsupp.ext fun l => zModIdentity_8 (a l)
private theorem zModDvdX {x : ZMod (p ^ (n + 1))} (h : digitAt p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def maximalIdealIdentity (p n : ℕ) [Fact p.Prime] : SymmCompCompSymmTheory.SecNilIsNilpotentSecData (zMod_112 p n) where
  sec c := c.val
  hSecEqZero := by simp
  mvPowerSeriesMembership := by rw [ZMod.val_one, Nat.cast_one]
  hSecEqC c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zModDvdX ((zModIdentity_8 x).trans h)
theorem subgroupIdentity : ∃ b : stableGL (ZMod (p ^ (n + 1))) →* stableGL (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceModP a) = reduceModP (g.1 a)) ∧ ∀ h m, stableGL.ActsBelow h m → ∃ g, b g = h ∧ stableGL.ActsBelow g m := by
  let b : stableGL (ZMod (p ^ (n + 1))) →* stableGL (ZMod p) :=
    { toFun g := ⟨SymmCompCompSymmTheory.linearEquivOfLinearMap (zMod_112 p n) g.1, g.2.mono fun l hl => by
        rw [SymmCompCompSymmTheory.toLinearMapIdentity_4, SymmCompCompSymmTheory.singleEqGrpOver, LinearEquiv.coe_coe, hl, SymmCompCompSymmTheory.grpOverEqSingle, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (SymmCompCompSymmTheory.oneIdentity_99 _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (SymmCompCompSymmTheory.mulIdentity_487 _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, stableGL.ActsBelow h m → stableGL.ActsBelow g m := fun h => by
    obtain ⟨g, hg, col⟩ := (maximalIdealIdentity p n).algebraMapEqAeval h.1 _ fun l => (maximalIdealIdentity p n).grpOverEqA (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, SymmCompCompSymmTheory.SecNilIsNilpotentSecData.liftEqSingle]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((maximalIdealIdentity p n).liftSubsetSupport _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [zModIdentity_352, zModIdentity_352]
  exact SymmCompCompSymmTheory.grpOverIdentity_15 _ g.1.toLinearMap a
private theorem finsuppIdentity_137 {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceModP (a i)) (i : σ ↪ ℕ) :
    ∃ g : stableGL (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, signIdentity, isOpenMemTarget⟩ := SymmCompCompSymmTheory.atTopIdentity_3 _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (maximalIdealIdentity p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (maximalIdealIdentity p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have hvImpl : ∀ l, SymmCompCompSymmTheory.grpOver (zMod_112 p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [isOpenMemTarget, zModIdentity_352, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, SymmCompCompSymmTheory.SecNilIsNilpotentSecData.grpOverEqA]
  obtain ⟨g, -, col⟩ := (maximalIdealIdentity p n).algebraMapEqAeval g₀ v hvImpl
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [signIdentity, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, SymmCompCompSymmTheory.SecNilIsNilpotentSecData.liftEqSingle]
private theorem matrixZModZModGt [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : stableGL (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    IsUniformLocal fun ω α => linearForm q ι (a α) ω := by
  convert (coordGt hq (i.trans ι)).locInProof (stableGLToRenaming q ι g) using 1
  funext ω α
  rw [← h, ← matrixZModIdentity_2 ι hq, finsuppEqCoord]
  rfl
theorem derivationIdentity {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceModP (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : stableGL (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  finsuppIdentity_137 a h i
theorem finsuppIdentityEquivFinGt {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceModP (a i)) : IsUniformLocal fun ω α => linearForm _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := finsuppIdentity_137 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact matrixZModZModGt ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem signIdentityEquivFinGt {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : IsUniformLocal fun ω α => linearForm p ι (a α) ω := by
  obtain ⟨g, signIdentity, hg⟩ := SymmCompCompSymmTheory.atTopIdentity_3 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact matrixZModZModGt ι (Fact.out : p.Prime).two_le (g := ⟨g, signIdentity⟩) hg
private theorem updateRowInProof_3 {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem zModIsUnit {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, digitAt p 0 (g l l') = 0) : P g := by
  have hIsUnitIffZMod : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ digitAt p 0 x = 0 := fun x => by rw [isUnitIffZMod, not_not]
  have : IsLocalHom (zMod_112 p n) := ⟨fun x hx => (isUnitIffZMod x).2 ((zModIdentity_8 x).trans_ne hx.ne_zero)⟩
  have := (zMod_112 p n).domain_isLocalRing
  refine SymmCompCompSymmTheory.MatrixAlgCondition.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (hIsUnitIffZMod _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := zModDvdX ((hIsUnitIffZMod c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using updateRowInProof_3 hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := updateRowInProof_3 (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end SubgroupCoreConditionCondition

def onePointZMod {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def onePointZMod_2 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem zModInfty {p q : ℕ} [NeZero q] {E₁ E₂ : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsUniformLocal (pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) ∧ IsDeterminedBy (pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) (pairVariables E₁ E₂) ∧
      IsDeterminedBy (pairVariables E₁ E₂) (pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      pairVariables (onePointZMod E₁ E₂ s) (onePointZMod_2 E₁ E₂ s) = e ∘ pairVariables E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (uniqueApplySymmApply e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end ArithmeticProofFramework.ResidueGeometry

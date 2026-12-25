module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.Submodule2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ToXSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G Bl matrixInProof_2 N X : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : MatrixSubmoduleGoodFailData H G matrixInProof_2 ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.SubringLamCondition D j (j + 1)) (hd : submoduleInProof_14 1 T.TotalDegreeValuationSubringCondition_2) (hvImpl : ∀ v, submoduleInProof_14 1 (T.artinLSeriesFilter v))
    (hF : MatrixPosCardBitsData H G Bl matrixInProof_2 ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : Bl × N ≃ zMod l) (v₀ : H) (i₀ : G)
    (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 ((Bool × Fin β) × N) (zMod l)) {fl : G → Equiv.Perm H} (hc : submonoidMatrix fl) (hβ : 0 < β)
    {B : FamElimInrDepNilData X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : Bl → _), T.inlGt fl κ s x = B.matrixNeNatAbs lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : AddMonoidAlgebraData}
    (h1 : p.e + 2 * card Bl ≤ acc * κ) (h2 : lo * card Bl ≤ p.b) (h3 : p.ζ + lo * card Bl ≤ hi * κ)
    (h4 : 804 * mvPolynomialIdentity (card Bl) R σ ≤ p.m) : ∃ A : LevelReduction.LogHeightCondition (submoduleInProof_6 l) H G β ld, LevelReduction.ElimCardCardCondition D j p fl π A ∧
      ∀ s v, submoduleBinaryPolynomial ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := submoduleEqInlGt ε v₀ i₀ e hd hvImpl hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × zMod l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, idealEqLog D (B.matrixNeNatAbs lo hi j κ I (fun b => toX (expIntegral ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (submoduleGtInlGt hd hvImpl hF fl s (X := fun (a : H × (Bool × Fin β) × zMod l → F) => expIntegral ε fun u t k => a (u, t, k))
      fun _ _ => CompCondition.existsArithmeticAbelianHeights _).filterLeB hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (expIntegral ε x b)) := by
    simp only [hI, expIntegral, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert termSumInProof hB h1 h2 h3 (fun b => toX (expIntegral ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma submonoidMatrixGtEquiv {k d : ℕ} {g : Fin d → zMod k} (h : Submodule.span NumberFieldLamCondition (Set.range g) = ⊤) :
    submonoidMatrix fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' hvImpl
  have key : ∀ a ∈ Submodule.span NumberFieldLamCondition (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : NumberFieldLamCondition, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [hvImpl] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def derivativeEqHahnSeries (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma reflInProof_4 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (derivativeEqHahnSeries j φ).SrcCompatAevalIffTgtData j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def toXInProof_2 (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def toXInProof (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (toXInProof_2 h d β ld + 2))

lemma valuationLeOne_27 {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    mvPolynomialIdentity m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * logLeNatAbs (2 ^ l)) := by
  rw [logLeNatAbs, Nat.log_pow one_lt_two, ← h, mvPolynomialIdentity]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma cardBound_9 {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma sqrtBound_6 {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma addBound_22 {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma addLeMul_19 {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma cardLeSqrt_3 (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @powGe Val.aevalEqZero_2 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma inlGtEqToX {Q H G matrixInProof_2 L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → FamElimInrDepNilData X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, LogIdentityCondition Y fl toX ((B q).t j))
    (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card matrixInProof_2) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ → ∀ q,
      ∃ T : MatrixSubmoduleGoodFailData H G matrixInProof_2 L Y, submoduleInProof_14 1 T.TotalDegreeValuationSubringCondition_2 ∧ (∀ v, submoduleInProof_14 1 (T.artinLSeriesFilter v)) ∧ ∀ (Bl : Type) [Fintype Bl] (κ : ℕ) s (x : Bl → _),
        T.inlGt fl κ s x = (B q).matrixNeNatAbs lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := submoduleGtMono (T := Q × Option H) (A := ((dualNumber ⊕ matrixInProof_2) ⊕ H × L) ⊕ (dualNumber ⊕ matrixInProof_2) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (signType_5 lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => signType_7 (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨valInProof_6 lo hi (B q) (I q) toX nm v₀ (A q) j,
    submoduleInProof_40 ((mvPolynomialInProof_1022 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => submoduleInProof_40 ((mvPolynomialInProof_1022 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun Bl _ κ s x => toXIdentity lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := mvPolynomialAeval_74 v <;> simp only [e, Option.elim]
    · exact signTypeLeD_2 lo hi (B q) (I q) toX nm h1 h2 _
    · refine signTypeLeD (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [CompCondition.existsArithmeticAbelianHeights _, CompCondition.const _]
  · simp only [valInProof_6, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _]
  · simp only [valInProof_6, Option.elim, Sum.elim_inr]

lemma existsSubmodule_36 [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.SubringLamCondition D j (j + 1)) {T : MatrixSubmoduleGoodFailData H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : submoduleInProof_14 1 T.TotalDegreeValuationSubringCondition_2) (hvImpl : ∀ v, submoduleInProof_14 1 (T.artinLSeriesFilter v)) (v₀ : H) (i₀ : G) {fl : G → Equiv.Perm H} (hc : submonoidMatrix fl) (hβ : 0 < β)
    {B : FamElimInrDepNilData X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (Bl : Type) [Fintype Bl] (κ : ℕ) s (x : Bl → _),
      T.inlGt fl κ s x = B.matrixNeNatAbs ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : toXInProof (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : DyadicCycleBound.LevelReduction.LogHeightCondition (submoduleInProof_6 l) H G β ld,
      DyadicCycleBound.LevelReduction.ElimCardCardCondition D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩ fl π A ∧
        ∀ s v, submoduleBinaryPolynomial (K * 2 ^ l * logLeNatAbs (2 ^ l)) (A s v) := by
  unfold toXInProof at hK
  obtain ⟨m, hm⟩ := hm
  have hn0Impl : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have hExpBound_11 : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) hn0Impl
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := cardBound_9 hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) hExpBound_11
  have hu := valuationLeOne_27 (c := toXInProof_2 (card H) (card G) β ld) hn0Impl hm
  have hlg : 2 ^ l ≤ 2 ^ l * logLeNatAbs (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold logLeNatAbs; positivity)
  let ε : Fin m × Fin n ≃ zMod l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (MatrixSubmoduleSrcData (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (zMod l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using addLeMul_19 (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have mulEqCard : MatrixPosCardBitsData H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (toXInProof_2 (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hn0Impl)
    · have := Nat.le_mul_of_pos_right (card H) hn0Impl
      have := Nat.div_le_self n 4
      simp [toXInProof_2]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * logLeNatAbs (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd hvImpl mulEqCard ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩)
    (by simpa [← hm] using sqrtBound_6 hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using addBound_22 (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => submoduleInProof_27 (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem submoduleLePow_5 {k d β ld b K C C' n J : ℕ} {g : Fin d → zMod k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span NumberFieldLamCondition (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (zMod k)), DecidablePred
      fun x : zMod k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {i2Impl : DecidableEq (zMod k)} {i3Impl : Fintype (zMod k × Fin d)} {i4Impl : DecidableEq (zMod k × Fin d)}
    (h : ∀ π : Equiv.Perm (zMod k), MvPolynomialHouseExpHouseData (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@SignTypeCondition _ (zMod k × Fin d) Pi.instFintype i2Impl i3Impl i4Impl _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : toXInProof (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hJImpl : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.SrcCompatAevalIffTgtData j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : zMod k,
        ∃ A : DyadicCycleBound.LevelReduction.LogHeightCondition (submoduleInProof_6 l) (zMod k) (Fin d) β ld,
          DyadicCycleBound.LevelReduction.ElimCardCardCondition D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, submoduleBinaryPolynomial (K * 2 ^ l * logLeNatAbs (2 ^ l)) (A s v) ∧
          ∀ a, CoeffSupportCondition j (j + 1) (A s v a) ∧ idealEqLog D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * logLeNatAbs (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (zMod k)) = instFintypeZMod from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : zMod k => existsValuationConditionSpec (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨hasDerivAtInProof, hI⟩ : ∃ hasDerivAtInProof : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (hasDerivAtInProof y).2 = (hasDerivAtInProof y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (BsImpl J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hJImpl)
  obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := inlGtEqToX (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => mvPolynomialEquivFinOfCardEqGt (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) hasDerivAtInProof) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold toXInProof at hK
      have hn0Impl : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) hn0Impl
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, mvPolynomialAeval_74, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (derivativeEqHahnSeries j φ).SubringLamCondition D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (mvPolynomialAeval_74 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, t3Impl⟩ := mvPolynomialInProof_1022 _ j (reflInProof_4 j φ) q
  obtain ⟨R, r1, r2⟩ := existsSubmodule_36 (V := derivativeEqHahnSeries j φ) ok t1 t2 0 ⟨0, hd⟩ (submonoidMatrixGtEquiv hg) hβ (hB q)
    (toX := fun y v => hasDerivAtInProof fun l => y (v, l)) t3Impl (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨submoduleInProof_14.lift' (V := derivativeEqHahnSeries j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨submoduleInProof_14.epImpl (V := derivativeEqHahnSeries j φ) (r2 s v) ok fun p => a p.1 p.2,
      submoduleInProof_14.filterLeB (V := derivativeEqHahnSeries j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory

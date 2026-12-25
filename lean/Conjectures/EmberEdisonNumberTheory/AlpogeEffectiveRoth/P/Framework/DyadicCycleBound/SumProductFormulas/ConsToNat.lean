module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {ι : Type} {s b T : ℕ}

def encInProof (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma mulLeCard_2 (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma submoduleGt_56 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (hJImpl : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, CompCondition (a · j k)) (ho : ∀ j k, CompCondition (o · j k)) :
    submoduleInProof_14 (encInProof s b) fun x => adjoinEqTop (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := mulLeCard_2 J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, submoduleInProof_14 (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      adjoinEqTop (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine submoduleInProof_27 (submoduleGt_19 (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => CompCondition.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (submoduleGt one).mono ?_ fun x => propextExactsEq ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, encInProof]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.ProdCoeSortCondition_2 (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  hasImpl : ∀ t, W.SrcCompatAevalIffTgtData (V.var t) dec
  encodeEqL : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def elimInr_57 (nm : V.matrixInProof_55 → N → F) (f : @MatrixOverCondition V) (v : @NumberFieldFinrankCondition_4 V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def encInvFun [Nonempty V.matrixInProof_55] (nm : V.matrixInProof_55 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def submoduleInProof_515 (dec : (K → F) → SignType × ℤ) (f : @MatrixOverCondition V) (v : @NumberFieldFinrankCondition_4 V → F) (o : K → F) : submoduleInProof_3 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma submoduleIdentity_157 [Nonempty V.matrixInProof_55] (h : W.ProdCoeSortCondition_2 V dec enc) {nm : V.matrixInProof_55 → N → F} (hn : nm.Injective)
    (f : @MatrixOverCondition V) (v : @NumberFieldFinrankCondition_4 V → F) : submoduleInProof_515 dec f v (encInvFun nm enc (elimInr_57 nm f v)) = @MatrixOverCondition.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [submoduleInProof_515, encInvFun, elimInr_57, MatrixOverCondition.ev, Sum.elim_inr, Sum.elim_inl, h.encodeEqL]
    rw [Function.leftInverse_invFun hn c.1]

lemma elimInrGt_2 [Nonempty ι] (nm : V.matrixInProof_55 → N → F) (f : @MatrixOverCondition V) (arg : @NumberFieldFinrankCondition_4 V → ι) (k) :
    CompCondition fun x : ι → F => elimInr_57 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact CompCondition.const _
  · rcases k with k | k
    exacts [CompCondition.const _, (CompCondition.existsArithmeticAbelianHeights _).map (c.2.2 k)]

lemma submoduleGt_78 (h : W.ProdCoeSortCondition_2 V dec enc) (f : @MatrixOverCondition V) (arg : @NumberFieldFinrankCondition_4 V → ι) (o : K → ι) :
    @submoduleInProof_14 W ι 10 fun x => submoduleInProof_515 dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (submoduleInProof_14.val (CompCondition.existsArithmeticAbelianHeights (arg (.inl 0))) (CompCondition.existsArithmeticAbelianHeights (arg (.inl 1))) (CompCondition.existsArithmeticAbelianHeights (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [submoduleInProof_515, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact actOutMatrix _ 1 _ _ ((CompCondition.existsArithmeticAbelianHeights (arg (.inl 0))).map c.2.1) (submoduleInProof_14.matrixEqAeval (h.hasImpl c.1) fun k => CompCondition.existsArithmeticAbelianHeights (o k))

lemma submoduleGtRel [Fintype K] [Fintype N] [Nonempty V.matrixInProof_55] (h : W.ProdCoeSortCondition_2 V dec enc) {nm : V.matrixInProof_55 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @NumberFieldFinrankCondition_4 V → ι) (rel : C → @MatrixOverCondition V) :
    @submoduleInProof_14 W ι (s * (b + 12) + encInProof s b) fun x => ∏ c, @MatrixOverCondition.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact submoduleInProof_40 oneGt fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have submoduleFrame_4 := @submoduleGt_56 (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => elimInr_57 nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (encInvFun nm enc)
    (fun c => elimInrGt_2 (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => CompCondition.existsArithmeticAbelianHeights _
  have read := submoduleGtProd fun c => submoduleGt_78 (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (submoduleCard (submoduleFrame_4.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + encInProof s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => encInvFun nm enc (elimInr_57 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have hEnc : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        encInvFun nm enc (elimInr_57 nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [hEnc]
    rw [sumIdentity_4 code fun u => ∏ c, submoduleInProof_515 dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => submoduleIdentity_157 h hn _ _

lemma argRel_2 [Fintype K] [Fintype N] [Nonempty V.matrixInProof_55] (h : W.ProdCoeSortCondition_2 V dec enc) {nm : V.matrixInProof_55 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (zMod T → ι → F) → submoduleInProof_3}
    (H : @subalgebraInProof_7 V _ _ s Θ) : @subalgebraInProof_7 W _ _ (s * (b + 13) + encInProof s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine submoduleArg (elimGt_2 (prodGt_3 (submoduleGtRel h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma pairwiseGtDisjoint [Nonempty V.matrixInProof_55] (h : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.matrixInProof_55 → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.matrixInProof_55 := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.matrixInProof_55 ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.matrixInProof_55) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem StarCastGtCondition.sizeLeSelfPow [Fintype K] (h : W.ProdCoeSortCondition_2 V dec enc) (h1 : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (zMod T → ι → F) → submoduleInProof_3} (H : @StarCastGtCondition V _ _ _ s α Φ) :
    @StarCastGtCondition W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + encInProof s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [encInProof]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.matrixInProof_55 with hE | _
  · refine submoduleArg (subalgebraInProof_7.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (encInProof s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := pairwiseGtDisjoint h1
    exact submoduleArg (argRel_2 h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def consToNat (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (valuationLeOne b (p.2 + D).toNat))

lemma signTypeEqP {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if consToNat b D p 0 = 0 then 0 else if consToNat b D p 1 = 0 then 1 else -1 : SignType),
      (normedFieldEqNorm (fun k : Fin b => consToNat b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : consToNat b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [consToNat]
  · simp only [consToNat, Fin.cons_succ]
    rw [kIdentity (by simp only at hh; omega)]
    simp only at hh; omega

end
end ArithmeticProofFramework.DyadicCycleBound

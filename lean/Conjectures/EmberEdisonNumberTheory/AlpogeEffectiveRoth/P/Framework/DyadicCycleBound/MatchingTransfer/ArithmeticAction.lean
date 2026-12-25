module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.SlotsIdle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure submoduleMatrix_23 (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  lab : ∀ b : J → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma submoduleMatrix_67 (π : Equiv.Perm J) : Nonempty (submoduleMatrix_23 π) := by
  obtain ⟨a, σ, a1, a2, a3, a4Impl, ackBound_2⟩ := existsEquivPerm π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (a4Impl s y).1, fun s y => (a4Impl s y).2.1, fun s y => (a4Impl s y).2.2.1,
    fun s y => (a4Impl s y).2.2.2, ackBound_2⟩

namespace submoduleMatrix_23
variable {π : Equiv.Perm J} (C : submoduleMatrix_23 π) {k : ℕ}

def toPArithmeticAction (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := valuationLeOne k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma aevalIff_17 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma yDistinct {s y} (h : C.toPArithmeticAction s y) : C.σ s y ≠ y := fun e => by simp [toPArithmeticAction, e] at h
lemma iffAevalIffYDistinct {s y} (h : C.σ s y ≠ y) : C.toPArithmeticAction s (C.σ s y) ↔ ¬ C.toPArithmeticAction s y := by
  simp only [toPArithmeticAction, C.inv, Ne, C.aevalIff_17] at h ⊢; omega
lemma addIdentity_505 (s y) : (adjoinEqTop (C.toPArithmeticAction s y) + adjoinEqTop (C.toPArithmeticAction s (C.σ s y)) : F) = adjoinEqTop (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.toPArithmeticAction s y := fun t => C.yDistinct t h
    simp [h, this]
  · by_cases t : C.toPArithmeticAction s y <;> simp [C.iffAevalIffYDistinct h, h, t]
lemma condIdentity (hk : card J ≤ 2 ^ k) (y b i) : toLinearMapToAddMonoidHom (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  kIdentity ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma condIdentity_2 (hk : card J ≤ 2 ^ k) (e s y b) :
    cbImpl e (C.u k y) (some (s, b)) = adjoinEqTop (C.toPArithmeticAction s (cond b y (C.σ s y))) := by
  cases b <;> simp [cbImpl, C.condIdentity hk, toPArithmeticAction, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma extendCondIff (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    extendCond e₁ (C.u k y) s (adjoinEqTop (C.toPArithmeticAction s y)) = extendCond e₁ (C.u k z) s (adjoinEqTop (C.toPArithmeticAction s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, valuationLeOne k (C.a i j) t = valuationLeOne k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← injectiveInProof.eq_iff, kIdentity ((C.lt ..).trans_le hk), kIdentity ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.aevalIff_17 s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.toPArithmeticAction s y <;> by_cases b : C.toPArithmeticAction s z <;>
    simp only [funext_iff, extendCond, pIff, a, b, ite_true, ite_false, extendIff, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold toPArithmeticAction at a b <;> grind

end submoduleMatrix_23

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure NameSpanChartKindData (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma NameSpanChartKindData.arithmeticActionImpl {c : J → Option (Bool × Fin τ) → F} (h : NameSpanChartKindData c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def cardLeN (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × submoduleInProof_75 R w → F) (p : (J × submoduleInProof_25 R) × BtImpl R τ w) : F :=
  evalEqUniv e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (cbImpl (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma uIdentity_7 (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × submoduleInProof_75 R w → F}
    (h1 : ∀ j, ComplIsComplStepRevData (Fintype.equivFin J j) (toLinearMapToAddMonoidHom (u j) true) (toLinearMapToAddMonoidHom (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : PrImpl (cardLeN e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [inlIdentity_3] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := prodIdentityIndep h3 (z, .inl false) t
      rw [funext_iff] at b2Impl b4Impl
      rcases s with (_ | _) | s
      · exact absurd rfl b3Impl
      · rw [← (h.tag z j t b1Impl).1 fun i => b2Impl (.inr i)]
        exact ((extendIff e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 b4Impl p).symm
      · simpa [cardLeN, evalEqUniv] using b2Impl (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.lab fun z => toLinearMapToAddMonoidHom (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [toLinearMapToAddMonoidHom, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (aIdentity_2 (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (aIdentity_2 (this _ i)) j)

lemma elimGtExtend (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) :
    InlIdentityInlCondition (fun p : J × Bool => c p.1 none = 1) (fun p => adjoinEqTop p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (adjoinEqTop (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (iffInrExacts (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [submoduleMatrix_23.u])
  rintro ⟨y, b⟩ t
  have t' := (h.arithmeticActionImpl (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.arithmeticActionImpl y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.arithmeticActionImpl y).2 t)
  have := h.tag z _ t₁ ((h.arithmeticActionImpl y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma iffElimInl (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (polynomialMvPolynomial_3 : J → V) :
    InlIdentityInlCondition (fun y => adjoinEqTop (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => adjoinEqTop (C.toPArithmeticAction s y))
      (fun y => Sum.elim (fun i => (adjoinEqTop (some (s, o) = i) : F)) (extendCond e₁ (C.u k y) s (adjoinEqTop (C.toPArithmeticAction s y)))) polynomialMvPolynomial_3 ↔
    ∀ y, adjoinEqTop (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → polynomialMvPolynomial_3 y = polynomialMvPolynomial_3 (C.σ s y) := by
  refine iffInrExacts (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := prodIdentityIndep (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.extendCondIff e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.toPArithmeticAction s y <;> simp [C.iffAevalIffYDistinct n', a]

lemma inlIdentityRecEq (hk : card J ≤ 2 ^ k) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    PrImpl (cardLeN e₁ e₂ e₃ c (C.u k) m) = adjoinEqTop (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [inlIdentity_3]
  refine propextExactsEq ?_
  rw [iffImp (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (pIff.1 (this.symm.trans (pIff.2 rfl))).symm), Option.forall]
  refine (and_iff_right (elimGtExtend e₂ h C)).trans ?_
  simp only [Function.comp_def, cardLeN, evalEqUniv, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.condIdentity_2 hk, C.addIdentity_505, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (iffElimInl e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (extendIff e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((iffElimInl e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((iffElimInl e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma inrEqElim (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F) (y s o) :
    cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      adjoinEqTop (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [cardLeN, evalEqUniv, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.condIdentity_2 hk, C.addIdentity_505]
lemma inrIdentity_15 (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F) (y s o) :
    cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = adjoinEqTop (C.toPArithmeticAction s y) := by
  simp only [cardLeN, evalEqUniv, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.condIdentity_2 hk]
lemma inlIdentity_34 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × submoduleInProof_75 R w → F) (y b) :
    cardLeN e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl

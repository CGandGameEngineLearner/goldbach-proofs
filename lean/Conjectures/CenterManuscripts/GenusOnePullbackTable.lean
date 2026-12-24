import Mathlib
import Conjectures.CenterManuscripts.PlaneCandidateTables.PullbackSearch

namespace Conjectures.CenterManuscripts.GenusOnePullbackProof

-- Reuse the elimination certificates and smooth enumeration of PullbackSearch.
abbrev T := List (ℤ × ℕ × ℕ)

noncomputable abbrev poly (l : T) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable abbrev Z (l : T) : Set (ℚ × ℚ) :=
  {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}

noncomputable abbrev q (l : T) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (poly l)

noncomputable abbrev absq (l : T) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))

noncomputable abbrev high (l : T) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧
  ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic],
    ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 →
        IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y

noncomputable abbrev K : Type := AlgebraicClosure ℚ

noncomputable abbrev par (l : T) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

noncomputable abbrev one (l : T) : Prop :=
  absq l ∧ ¬ high l ∧ ¬ par l

noncomputable abbrev bad (l : T) (u : ℚ × ℚ) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0

private lemma valid_natPair_one (m : ℕ) : HilbertRationalCodec.valid (Nat.pair m 1) := by
  simp [HilbertRationalCodec.valid, HilbertRationalCodec.canonical, Nat.unpair_pair]

private lemma denseIndex_eq_card (k : ℕ) :
    HilbertRationalCodec.denseIndex k = ((Finset.range k).filter HilbertRationalCodec.valid).card := by
  unfold HilbertRationalCodec.denseIndex
  have h1 : ((List.range k).filter (fun n => decide (HilbertRationalCodec.valid n))).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup h1]
  congr 1
  ext n
  simp

private lemma denseIndex_strictMono_valid {k₁ k₂ : ℕ}
    (h1 : HilbertRationalCodec.valid k₁) (hlt : k₁ < k₂) :
    HilbertRationalCodec.denseIndex k₁ < HilbertRationalCodec.denseIndex k₂ := by
  rw [denseIndex_eq_card, denseIndex_eq_card]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h1⟩,
      fun h => (Nat.lt_irrefl k₁) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hx1) hlt), hx2⟩

private lemma rawCode_le_pair_encode (x : ℚ) :
    HilbertRationalCodec.rawCode x ≤
      Nat.pair (@Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable x) 1 := by
  by_contra hlt
  push Not at hlt
  set n := @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable x
  let S : Finset ℕ := (Finset.range (n + 1)).image (fun m => Nat.pair m 1)
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have := congrArg (fun t => t.unpair.1) hab
      simpa [Nat.unpair_pair] using this), Finset.card_range]
  have hsub : S ⊆ (Finset.range (HilbertRationalCodec.rawCode x)).filter HilbertRationalCodec.valid := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hle : Nat.pair m 1 ≤ Nat.pair n 1 :=
      (show StrictMono (fun i => Nat.pair i 1) from fun _ _ h => Nat.pair_lt_pair_left 1 h).monotone hmn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hle hlt), valid_natPair_one m⟩
  have hle_card := Finset.card_le_card hsub
  have henc : HilbertRationalCodec.denseIndex (HilbertRationalCodec.rawCode x) = n :=
    (HilbertRationalCodec.denseIndex_encode x).symm
  rw [hcard, ← denseIndex_eq_card, henc] at hle_card
  omega

private def rawCodeOfEncode (n : ℕ) : ℕ :=
  (List.range (Nat.pair n 1 + 1)).foldl
    (fun acc k => if HilbertRationalCodec.valid k ∧ HilbertRationalCodec.denseIndex k = n then k else acc) 0

private lemma rawCodeOfEncode_eq (x : ℚ) :
    rawCodeOfEncode (@Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable x) =
      HilbertRationalCodec.rawCode x := by
  set n := @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable x
  have hdx : HilbertRationalCodec.denseIndex (HilbertRationalCodec.rawCode x) = n :=
    (HilbertRationalCodec.denseIndex_encode x).symm
  have huniq : ∀ k, HilbertRationalCodec.valid k ∧ HilbertRationalCodec.denseIndex k = n ↔
      k = HilbertRationalCodec.rawCode x := by
    intro k
    constructor
    · rintro ⟨hk, hdk⟩
      rcases lt_trichotomy k (HilbertRationalCodec.rawCode x) with h | h | h
      · exact absurd (hdk.trans hdx.symm) (ne_of_lt (denseIndex_strictMono_valid hk h))
      · exact h
      · exact absurd (hdx.trans hdk.symm)
          (ne_of_lt (denseIndex_strictMono_valid (HilbertRationalCodec.rawCode_valid x) h))
    · rintro rfl
      exact ⟨HilbertRationalCodec.rawCode_valid x, hdx⟩
  have hfold : ∀ (L : List ℕ) (init : ℕ),
      (HilbertRationalCodec.rawCode x ∈ L →
        L.foldl (fun acc k => if HilbertRationalCodec.valid k ∧ HilbertRationalCodec.denseIndex k = n then k else acc) init =
          HilbertRationalCodec.rawCode x) ∧
      (HilbertRationalCodec.rawCode x ∉ L →
        L.foldl (fun acc k => if HilbertRationalCodec.valid k ∧ HilbertRationalCodec.denseIndex k = n then k else acc) init =
          init) := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a L ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      by_cases ha : a = HilbertRationalCodec.rawCode x
      · subst ha
        have hcond : HilbertRationalCodec.valid (HilbertRationalCodec.rawCode x) ∧
            HilbertRationalCodec.denseIndex (HilbertRationalCodec.rawCode x) = n :=
          (huniq _).mpr rfl
        simp only [hcond, ↓reduceIte, true_or, not_true_eq_false, IsEmpty.forall_iff, and_true,
          forall_true_left]
        by_cases hmem : HilbertRationalCodec.rawCode x ∈ L
        · exact (ih (HilbertRationalCodec.rawCode x)).1 hmem
        · exact (ih (HilbertRationalCodec.rawCode x)).2 hmem
      · have hcond : ¬ (HilbertRationalCodec.valid a ∧ HilbertRationalCodec.denseIndex a = n) :=
          fun h => ha ((huniq a).mp h)
        have hne : HilbertRationalCodec.rawCode x ≠ a := Ne.symm ha
        simp only [hcond, ↓reduceIte, hne, false_or]
        exact ih init
  exact (hfold _ 0).1 (List.mem_range.mpr (Nat.lt_succ_of_le (rawCode_le_pair_encode x)))

private lemma primrec_rawCode : Primrec HilbertRationalCodec.rawCode := by
  have hstep : Primrec₂ (fun (n : ℕ) (st : ℕ × ℕ) =>
      if HilbertRationalCodec.valid st.2 ∧ HilbertRationalCodec.denseIndex st.2 = n then st.2 else st.1) :=
    Primrec.ite
      ((HilbertRationalCodec.valid_computable.comp (Primrec.snd.comp Primrec.snd)).and
        (Primrec.eq.comp (HilbertRationalCodec.denseIndex_computable.comp (Primrec.snd.comp Primrec.snd))
          Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)
  have hof : Primrec rawCodeOfEncode :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const 1))))
      (Primrec.const 0)
      hstep
  exact (hof.comp Primrec.encode).of_eq rawCodeOfEncode_eq

private lemma primrec_rat_num : Primrec (fun x : ℚ => x.num) := by
  refine ((Primrec.ofNat ℤ).comp (Primrec.fst.comp (Primrec.unpair.comp primrec_rawCode))).of_eq ?_
  intro x
  simp only [HilbertRationalCodec.rawCode, Nat.unpair_pair]
  have henc : Equiv.intEquivNat x.num = Encodable.encode x.num := by
    cases x.num <;> rfl
  rw [henc, Denumerable.ofNat_encode]

private lemma primrec_rat_den : Primrec (fun x : ℚ => x.den) := by
  refine (Primrec.snd.comp (Primrec.unpair.comp primrec_rawCode)).of_eq ?_
  intro x
  simp [HilbertRationalCodec.rawCode]

private lemma isUnit_iff_deg_zero_field {F : Type} [Field F] {p : MvPolynomial (Fin 2) F}
    (hp : p ≠ 0) : IsUnit p ↔ p.totalDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    have hmul : (u : MvPolynomial (Fin 2) F) * (u⁻¹ : (MvPolynomial (Fin 2) F)ˣ) = 1 := u.mul_inv
    have hdeg := congrArg MvPolynomial.totalDegree hmul
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp (Units.ne_zero u⁻¹),
      MvPolynomial.totalDegree_one] at hdeg
    omega
  · intro h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [hC, h, map_zero])
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

private lemma absq_imp_irred {l : T} (h : absq l) : Irreducible (q l) := by
  have hcomp : MvPolynomial.map (Int.castRingHom K) (poly l) =
      MvPolynomial.map (algebraMap ℚ K) (q l) := by
    dsimp only [q]
    rw [MvPolynomial.map_map]
    congr 1
  have hK : Irreducible (MvPolynomial.map (algebraMap ℚ K) (q l)) := hcomp ▸ h
  have hinj : Function.Injective (algebraMap ℚ K) := RingHom.injective (algebraMap ℚ K)
  have hdeg : ∀ g : MvPolynomial (Fin 2) ℚ,
      (MvPolynomial.map (algebraMap ℚ K) g).totalDegree = g.totalDegree := by
    intro g
    unfold MvPolynomial.totalDegree
    congr 1
    ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hq0 : q l ≠ 0 := fun h0 => hK.ne_zero (by rw [h0, map_zero])
  refine ⟨fun hu => hK.not_isUnit (hu.map (MvPolynomial.map (algebraMap ℚ K))), fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h0 => hq0 (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hq0 (by rw [hab, h0, mul_zero])
  have habK : MvPolynomial.map (algebraMap ℚ K) (q l) =
      MvPolynomial.map (algebraMap ℚ K) a * MvPolynomial.map (algebraMap ℚ K) b := by
    rw [hab, map_mul]
  rcases hK.isUnit_or_isUnit habK with hu | hu
  · left
    rw [isUnit_iff_deg_zero_field ha0, ← hdeg a]
    exact (isUnit_iff_deg_zero_field (fun h0 => ha0 (MvPolynomial.map_injective _ hinj (h0.trans (map_zero _).symm)))).mp hu
  · right
    rw [isUnit_iff_deg_zero_field hb0, ← hdeg b]
    exact (isUnit_iff_deg_zero_field (fun h0 => hb0 (MvPolynomial.map_injective _ hinj (h0.trans (map_zero _).symm)))).mp hu

private def scaleT (c : ℤ) (l : T) : T :=
  l.map fun t => (c * t.1, t.2)

private def subT (l₁ l₂ : T) : T :=
  l₁ ++ scaleT (-1) l₂

private def mulT (l₁ l₂ : T) : T :=
  HilbertSingularDecisionAux.mulList l₁ l₂

private def d0T (l : T) : T := HilbertSingularDecisionAux.pderiv0List l

private def d1T (l : T) : T := HilbertSingularDecisionAux.pderiv1List l

private def liftUniv (j : Fin 2) (w : List (ℤ × ℕ)) : T :=
  w.map fun t => if j = 0 then (t.1, t.2, 0) else (t.1, 0, t.2)

private lemma poly_append (l₁ l₂ : T) : poly (l₁ ++ l₂) = poly l₁ + poly l₂ := by
  simp [poly, List.map_append, List.sum_append]

private lemma poly_scaleT (c : ℤ) (l : T) : poly (scaleT c l) = MvPolynomial.C c * poly l := by
  induction l with
  | nil => simp [scaleT, poly]
  | cons t l ih =>
    simp only [scaleT, List.map_cons, poly, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    simp only [map_mul]
    ring

private lemma poly_subT (l₁ l₂ : T) : poly (subT l₁ l₂) = poly l₁ - poly l₂ := by
  simp [subT, poly_append, poly_scaleT]
  ring

private lemma poly_mulT (l₁ l₂ : T) : poly (mulT l₁ l₂) = poly l₁ * poly l₂ :=
  HilbertSingularDecisionAux.poly_mulList l₁ l₂

private lemma poly_d0T (l : T) : poly (d0T l) = MvPolynomial.pderiv 0 (poly l) :=
  HilbertSingularDecisionAux.poly_pderiv0List l

private lemma poly_d1T (l : T) : poly (d1T l) = MvPolynomial.pderiv 1 (poly l) :=
  HilbertSingularDecisionAux.poly_pderiv1List l

private lemma q_append (l₁ l₂ : T) : q (l₁ ++ l₂) = q l₁ + q l₂ := by
  unfold q
  rw [poly_append, map_add]

private lemma q_scaleT (c : ℤ) (l : T) : q (scaleT c l) = MvPolynomial.C (c : ℚ) * q l := by
  unfold q
  rw [poly_scaleT, map_mul, MvPolynomial.map_C]
  rfl

private lemma q_subT (l₁ l₂ : T) : q (subT l₁ l₂) = q l₁ - q l₂ := by
  unfold q
  rw [poly_subT, map_sub]

private lemma q_mulT (l₁ l₂ : T) : q (mulT l₁ l₂) = q l₁ * q l₂ := by
  unfold q
  rw [poly_mulT, map_mul]

private lemma poly_liftUniv (j : Fin 2) (w : List (ℤ × ℕ)) :
    poly (liftUniv j w) = Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℤ) (SingularPoints.U w) := by
  induction w with
  | nil => simp [liftUniv, poly, SingularPoints.U]
  | cons t w ih =>
    simp only [liftUniv, poly, SingularPoints.U, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih]
    fin_cases j <;> simp [Polynomial.aeval_X]

private lemma q_liftUniv (j : Fin 2) (w : List (ℤ × ℕ)) :
    q (liftUniv j w) = Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) (SingularPoints.U w) := by
  unfold q
  rw [poly_liftUniv]
  let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.map (Int.castRingHom ℚ)).toIntAlgHom
  change φ _ = _
  rw [← Polynomial.aeval_algHom_apply,
    show φ (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X (Int.castRingHom ℚ) j]

private lemma liftUniv_ne_nil_iff (j : Fin 2) (w : List (ℤ × ℕ)) :
    poly (liftUniv j w) ≠ poly [] ↔ SingularPoints.U w ≠ 0 := by
  rw [poly_liftUniv, show poly [] = 0 by simp [poly]]
  apply not_congr
  constructor
  · intro h
    let a := MvPolynomial.aeval (R := ℤ) (fun _ : Fin 2 => (Polynomial.X : Polynomial ℤ))
    have eq := congrArg a h
    rw [← Polynomial.aeval_algHom_apply, show a (MvPolynomial.X j) = Polynomial.X from MvPolynomial.aeval_X _ _,
      Polynomial.aeval_X_left_apply, map_zero] at eq
    exact eq
  · intro h
    rw [h, map_zero]

private lemma clearD_poly (g : MvPolynomial (Fin 2) ℚ) :
    ∃ z : ℤ, 0 < z ∧ ∃ w : T, q w = MvPolynomial.C (z : ℚ) * g := by
  have hraw : ∃ z : ℤ, z ≠ 0 ∧ ∃ w : T, q w = MvPolynomial.C (z : ℚ) * g := by
    induction g using MvPolynomial.induction_on with
    | C r =>
      refine ⟨(r.den : ℤ), by exact_mod_cast r.den_ne_zero, [(r.num, 0, 0)], ?_⟩
      simp only [q, poly, List.map_singleton, List.sum_singleton, pow_zero, mul_one]
      rw [MvPolynomial.map_C, ← map_mul]
      congr 1
      simp only [eq_intCast, Int.cast_natCast]
      rw [mul_comm, Rat.mul_den_eq_num]
    | add x y hx hy =>
      obtain ⟨u, hu, v, hv⟩ := hx
      obtain ⟨w, hw, t, ht⟩ := hy
      refine ⟨u * w, mul_ne_zero hu hw, scaleT w v ++ scaleT u t, ?_⟩
      unfold q at hv ht ⊢
      rw [poly_append, poly_scaleT, poly_scaleT, map_add, map_mul, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_C, hv, ht]
      simp only [eq_intCast, Int.cast_mul, map_mul]
      ring
    | mul_X p k ih =>
      obtain ⟨u, hu, v, hv⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w : T, q w = MvPolynomial.X k := by
        fin_cases k
        · exact ⟨[(1, 1, 0)], by simp [q, poly]⟩
        · exact ⟨[(1, 0, 1)], by simp [q, poly]⟩
      refine ⟨u, hu, mulT v w, ?_⟩
      unfold q at hv hw ⊢
      rw [poly_mulT, map_mul, hv, hw, mul_assoc]
  obtain ⟨z, hz, w, hw⟩ := hraw
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · refine ⟨-z, by omega, scaleT (-1) w, ?_⟩
    unfold q at hw ⊢
    rw [poly_scaleT, map_mul, MvPolynomial.map_C, hw]
    simp only [Int.cast_neg, map_neg, map_one]
    ring
  · exact ⟨z, hgt, w, hw⟩

private lemma repr_univ (f : Polynomial ℤ) : ∃ w : List (ℤ × ℕ), SingularPoints.U w = f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u ++ v, by rw [← hu, ← hv]; simp [SingularPoints.U]⟩
  | monomial n z =>
    exact ⟨[(z, n)], by simp only [SingularPoints.U, List.map_singleton, List.sum_singleton,
      Polynomial.C_mul_X_pow_eq_monomial]⟩

private lemma exists_elim_cert {l g : T} (hp : Irreducible (q l)) (hg : ¬ (q l ∣ q g)) (j : Fin 2) :
    ∃ (w : List (ℤ × ℕ)) (a b : T),
      poly (liftUniv j w) ≠ poly [] ∧
      poly (liftUniv j w) = poly (mulT a l ++ mulT b g) := by
  let A := MvPolynomial (Fin 2) ℚ
  have hfin : Module.Finite ℚ (A ⧸ Ideal.span ({q l, q g} : Set A)) :=
    Conjectures.CenterManuscripts.EliminationQuotient (q l) (q g) hp hg
  let I := Ideal.span ({q l, q g} : Set A)
  let π := Ideal.Quotient.mkₐ ℤ I
  have ha : IsAlgebraic ℚ (π (MvPolynomial.X j : A)) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  obtain ⟨f, hf, he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ (A ⧸ I)).mpr ha
  rw [Polynomial.aeval_algHom_apply] at he
  have hmem : Polynomial.aeval (MvPolynomial.X j : A) f ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨aQ, bQ, hab⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨u, hu, a, ha'⟩ := clearD_poly aQ
  obtain ⟨v, hv, b, hb'⟩ := clearD_poly bQ
  obtain ⟨w, hw⟩ := repr_univ (Polynomial.C (u * v) * f)
  have hnz : SingularPoints.U w ≠ 0 := by
    rw [hw]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (ne_of_gt hu) (ne_of_gt hv))) hf
  refine ⟨w, scaleT v a, scaleT u b, (liftUniv_ne_nil_iff j w).mpr hnz, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial (Fin 2) ℤ → MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.map_injective _ (fun x y h => by exact_mod_cast (show (x : ℚ) = y from h))
  apply hinj
  change q (liftUniv j w) = q (mulT (scaleT v a) l ++ mulT (scaleT u b) g)
  rw [q_liftUniv, hw, map_mul, Polynomial.aeval_C, ← hab, q_append, q_mulT, q_mulT,
    q_scaleT, q_scaleT, ha', hb']
  have hcast : ∀ z : ℤ, algebraMap ℤ A z = MvPolynomial.C (z : ℚ) := fun z => by
    simp [A]
  rw [hcast, Int.cast_mul, map_mul]
  ring

private abbrev ElimCert := List (ℤ × ℕ) × T × T
private abbrev ElimPair := ElimCert × ElimCert
private def elimOk (j : Fin 2) (l g : T) (ec : ElimCert) : Prop :=
  poly (liftUniv j ec.1) ≠ poly [] ∧
  poly (liftUniv j ec.1) = poly (mulT ec.2.1 l ++ mulT ec.2.2 g)

private def pairWeight (ep : ElimPair) : ℕ :=
  max (SingularPoints.weight ep.1.1) (SingularPoints.weight ep.2.1)

private def smoothPred (u : ℚ × ℚ) (l : T) : Prop :=
  HilbertSingularDecisionAux.evalPolyClear (d0T l) ((u.1.num, u.1.den), (u.2.num, u.2.den)) ≠ 0 ∨
  HilbertSingularDecisionAux.evalPolyClear (d1T l) ((u.1.num, u.1.den), (u.2.num, u.2.den)) ≠ 0

private noncomputable def findSmoothInBox (l : T) (B : ℕ) : List (ℚ × ℚ) := by
  classical
  exact (HilbertEnumeration.enumerate B l).filter fun u => decide (smoothPred u l)

private lemma primrec_scaleT : Primrec₂ scaleT :=
  Primrec.list_map Primrec.snd
    (Primrec.pair
      (HilbertSingularDecisionAux.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_subT : Primrec₂ subT :=
  Primrec.list_append.comp Primrec.fst (primrec_scaleT.comp (Primrec.const (-1 : ℤ)) Primrec.snd)

private lemma primrec_mulT : Primrec₂ mulT :=
  HilbertSingularDecisionAux.primrec_mulList

private lemma primrec_d0T : Primrec d0T :=
  HilbertSingularDecisionAux.primrec_pderiv0List

private lemma primrec_d1T : Primrec d1T :=
  HilbertSingularDecisionAux.primrec_pderiv1List

private lemma primrec_liftUniv (j : Fin 2) : Primrec (liftUniv j) := by
  have hterm : Primrec (fun t : ℤ × ℕ => if j = 0 then (t.1, t.2, 0) else (t.1, 0, t.2)) := by
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const 0))
    · simp only [hj, ↓reduceIte]
      exact Primrec.pair Primrec.fst (Primrec.pair (Primrec.const 0) Primrec.snd)
  exact Primrec.list_map Primrec.id (hterm.comp Primrec.snd)

private lemma primrec_elimOk (j : Fin 2) :
    PrimrecPred (fun x : (T × T) × ElimCert => elimOk j x.1.1 x.1.2 x.2) := by
  have heq : PrimrecRel (fun l r : T => poly l = poly r) :=
    Conjectures.CenterManuscripts.SparsePlaneEquality
  have hl : Primrec (fun x : (T × T) × ElimCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hg : Primrec (fun x : (T × T) × ElimCert => x.1.2) := Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun x : (T × T) × ElimCert => liftUniv j x.2.1) :=
    (primrec_liftUniv j).comp (Primrec.fst.comp Primrec.snd)
  have ha : Primrec (fun x : (T × T) × ElimCert => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun x : (T × T) × ElimCert => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hrhs := Primrec.list_append.comp (primrec_mulT.comp ha hl) (primrec_mulT.comp hb hg)
  exact (heq.comp hw (Primrec.const ([] : T))).not.and (heq.comp hw hrhs)

private lemma primrec_pairWeight : Primrec pairWeight :=
  Primrec.nat_max.comp
    (SingularPoints.weightP.comp (Primrec.fst.comp Primrec.fst))
    (SingularPoints.weightP.comp (Primrec.fst.comp Primrec.snd))

private lemma primrec_findSmoothInBox : Primrec₂ findSmoothInBox := by
  classical
  have hrel : PrimrecRel smoothPred := by
    have hpt : Primrec (fun p : (ℚ × ℚ) × T =>
        ((p.1.1.num, p.1.1.den), (p.1.2.num, p.1.2.den))) :=
      Primrec.pair
        (Primrec.pair (primrec_rat_num.comp (Primrec.fst.comp Primrec.fst))
          (primrec_rat_den.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (primrec_rat_num.comp (Primrec.snd.comp Primrec.fst))
          (primrec_rat_den.comp (Primrec.snd.comp Primrec.fst)))
    exact (Primrec.eq.comp
        (HilbertSingularDecisionAux.primrec_evalPolyClear.comp (primrec_d0T.comp Primrec.snd) hpt)
        (Primrec.const (0 : ℤ))).not.or
      (Primrec.eq.comp
        (HilbertSingularDecisionAux.primrec_evalPolyClear.comp (primrec_d1T.comp Primrec.snd) hpt)
        (Primrec.const (0 : ℤ))).not
  exact (PrimrecRel.listFilter hrel).comp
    (HilbertEnumeration.prim_enumerate.comp Primrec.snd Primrec.fst) Primrec.fst

private lemma smoothPred_iff (u : ℚ × ℚ) (l : T) (hu : u ∈ Z l) :
    smoothPred u l ↔ ¬ bad l u := by
  have hp1 : 0 < u.1.den ∧ u.1.num.natAbs.Coprime u.1.den := ⟨u.1.pos, u.1.reduced⟩
  have hp2 : 0 < u.2.den ∧ u.2.num.natAbs.Coprime u.2.den := ⟨u.2.pos, u.2.reduced⟩
  have hev0 := HilbertSingularDecisionAux.evalPolyClear_eq_zero_iff (d0T l)
    ((u.1.num, u.1.den), (u.2.num, u.2.den)) hp1 hp2
  have hev1 := HilbertSingularDecisionAux.evalPolyClear_eq_zero_iff (d1T l)
    ((u.1.num, u.1.den), (u.2.num, u.2.den)) hp1 hp2
  rw [HilbertSingularDecisionAux.mkRatSafe_rat, HilbertSingularDecisionAux.mkRatSafe_rat] at hev0 hev1
  change (HilbertSingularDecisionAux.evalPolyClear (d0T l) ((u.1.num, u.1.den), (u.2.num, u.2.den)) ≠ 0 ∨
      HilbertSingularDecisionAux.evalPolyClear (d1T l) ((u.1.num, u.1.den), (u.2.num, u.2.den)) ≠ 0) ↔
    ¬ (u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0)
  simp only [ne_eq, hev0, hev1]
  have hp0 : HilbertSingularDecisionAux.poly (d0T l) = MvPolynomial.pderiv 0 (poly l) := poly_d0T l
  have hp1' : HilbertSingularDecisionAux.poly (d1T l) = MvPolynomial.pderiv 1 (poly l) := poly_d1T l
  rw [hp0, hp1']
  constructor
  · intro h ⟨_, hall⟩
    rcases h with h0 | h1
    · exact h0 (hall 0)
    · exact h1 (hall 1)
  · intro hnb
    by_contra h
    push Not at h
    apply hnb
    refine ⟨hu, fun i => ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2

private lemma mem_findSmoothInBox_sound {l : T} {B : ℕ} {u : ℚ × ℚ}
    (hu : u ∈ findSmoothInBox l B) : u ∈ Z l ∧ ¬ bad l u := by
  classical
  have hf := List.mem_filter.mp hu
  have hroot : HilbertEnumeration.evaluateRational l u = 0 := HilbertEnumeration.root_of_mem hf.1
  have hz : u ∈ Z l := by
    change MvPolynomial.aeval ![u.1, u.2] (poly l) = 0
    have hag := HilbertHeightAssembly.eval_agree l u
    exact hag.trans hroot
  exact ⟨hz, (smoothPred_iff u l hz).mp (of_decide_eq_true hf.2)⟩

private lemma mem_findSmoothInBox_of_box {l : T} {B : ℕ} {u : ℚ × ℚ}
    (hz : u ∈ Z l) (hnb : ¬ bad l u)
    (hx₁ : u.1.num.natAbs ≤ B) (hx₂ : u.1.den ≤ B)
    (hy₁ : u.2.num.natAbs ≤ B) (hy₂ : u.2.den ≤ B) :
    u ∈ findSmoothInBox l B := by
  classical
  refine List.mem_filter.mpr ⟨?_, decide_eq_true ((smoothPred_iff u l hz).mpr hnb)⟩
  have hroot : HilbertEnumeration.evaluateRational l u = 0 := by
    rw [← HilbertHeightAssembly.eval_agree]
    exact hz
  exact HilbertEnumeration.mem_of_root_in_box hroot hx₁ hx₂ hy₁ hy₂

private lemma eval_bound_of_elimOk {j : Fin 2} {l g : T} {ec : ElimCert}
    (hok : elimOk j l g ec) {u : ℚ × ℚ}
    (hl : MvPolynomial.aeval ![u.1, u.2] (poly l) = 0)
    (hg : MvPolynomial.aeval ![u.1, u.2] (poly g) = 0) :
    let x := (![u.1, u.2] : Fin 2 → ℚ) j
    x.num.natAbs ≤ SingularPoints.weight ec.1 ∧ x.den ≤ SingularPoints.weight ec.1 := by
  have hnz : SingularPoints.U ec.1 ≠ 0 := (liftUniv_ne_nil_iff j ec.1).mp hok.1
  apply SingularPoints.rootBound ec.1 ((![u.1, u.2] : Fin 2 → ℚ) j) hnz
  let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℚ := MvPolynomial.aeval ![u.1, u.2]
  have hev := congrArg φ hok.2
  rw [poly_liftUniv, ← Polynomial.aeval_algHom_apply] at hev
  have hX : φ (MvPolynomial.X j) = (![u.1, u.2] : Fin 2 → ℚ) j := MvPolynomial.aeval_X _ j
  rw [hX, poly_append, poly_mulT, poly_mulT, map_add, map_mul, map_mul] at hev
  change Polynomial.aeval ((![u.1, u.2] : Fin 2 → ℚ) j) (SingularPoints.U ec.1) =
    φ (poly ec.2.1) * MvPolynomial.aeval ![u.1, u.2] (poly l) +
    φ (poly ec.2.2) * MvPolynomial.aeval ![u.1, u.2] (poly g) at hev
  rw [hl, hg, mul_zero, mul_zero, add_zero] at hev
  exact hev


private abbrev Pt := ℚ × ℚ
private abbrev D := ℚ × ℚ × T × T × T
private abbrev Input := T × D × List ℚ
private noncomputable abbrev ev (l : T) (u : Pt) := MvPolynomial.aeval ![u.1,u.2] (poly l)

private def fiber (r d : T) (c : ℚ) :=
  subT (scaleT (Int.ofNat c.den) r) (scaleT c.num d)

private def collect (r d : T) (v : List ℚ) (a : T) :=
  v.foldl (fun b c => mulT b (fiber r d c)) a

private def prepare (x : Input) : T × T :=
  (x.1, collect x.2.1.2.2.1 x.2.1.2.2.2.2 x.2.2 x.2.1.2.2.2.2)

private lemma prepareP : Primrec prepare := by
  have ht : Primrec (fun x : Input => x.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hr := Primrec.fst.comp ht
  have hd := Primrec.snd.comp (Primrec.snd.comp ht)
  have step : Primrec₂ (fun (x : Input) (y : T × ℚ) =>
      mulT y.1 (fiber x.2.1.2.2.1 x.2.1.2.2.2.2 y.2)) :=
    (primrec_mulT.comp (Primrec.fst.comp Primrec.snd)
      (primrec_subT.comp
        (primrec_scaleT.comp (HilbertSingularDecisionAux.primrec_int_ofNat.comp
          (primrec_rat_den.comp (Primrec.snd.comp Primrec.snd))) (hr.comp Primrec.fst))
        (primrec_scaleT.comp (primrec_rat_num.comp (Primrec.snd.comp Primrec.snd))
          (hd.comp Primrec.fst)))).to₂
  exact Primrec.pair Primrec.fst (Primrec.list_foldl (Primrec.snd.comp Primrec.snd) hd step)

private lemma collect_ndvd {l r d : T} (hp : Prime (q l))
    (hn : ∀ c : ℚ, ¬ q l ∣ q r - MvPolynomial.C c * q d)
    (v : List ℚ) (a : T) (ha : ¬ q l ∣ q a) : ¬ q l ∣ q (collect r d v a) := by
  induction v generalizing a with
  | nil => exact ha
  | cons c v ih =>
    apply ih (mulT a (fiber r d c))
    rw [q_mulT]
    intro h
    have hd := (hp.dvd_or_dvd h).resolve_left ha
    apply hn c
    have eq : q (fiber r d c) = MvPolynomial.C (c.den : ℚ) * (q r - MvPolynomial.C c * q d) := by
      unfold fiber
      rw [q_subT, q_scaleT, q_scaleT]
      have hm : (MvPolynomial.C (c.den : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C c =
          MvPolynomial.C (c.num : ℚ) := by
        rw [← map_mul, mul_comm, Rat.mul_den_eq_num]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      linear_combination (q d) * hm
    rw [eq] at hd
    obtain ⟨k,hk⟩ := hd
    have hc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    refine ⟨MvPolynomial.C ((c.den : ℚ)⁻¹) * k, ?_⟩
    have he := congrArg (fun p => MvPolynomial.C ((c.den : ℚ)⁻¹) * p) hk
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at he
    rw [he]
    ring

private lemma collect_eval (r d : T) (u : Pt) (v : List ℚ) (a : T) :
    ev (collect r d v a) u = 0 ↔ ev a u = 0 ∨ ∃ c ∈ v, ev r u = c * ev d u := by
  induction v generalizing a with
  | nil => simp [collect]
  | cons c v ih =>
    have hf : ev (fiber r d c) u = 0 ↔ ev r u = c * ev d u := by
      have hc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
      have e : ev (fiber r d c) u = (c.den : ℚ) * (ev r u - c * ev d u) := by
        unfold ev fiber
        rw [poly_subT,poly_scaleT,poly_scaleT,map_sub,map_mul,map_mul,MvPolynomial.aeval_C,
          MvPolynomial.aeval_C]
        change (Int.ofNat c.den : ℚ) * ev r u - (c.num : ℚ) * ev d u = _
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [mul_sub, ← mul_assoc, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
      rw [e,mul_eq_zero,or_iff_right hc,sub_eq_zero]
    change ev (collect r d v (mulT a (fiber r d c))) u = 0 ↔ _
    rw [ih,show ev (mulT a (fiber r d c)) u = ev a u * ev (fiber r d c) u by
      unfold ev; rw [poly_mulT,map_mul],mul_eq_zero,hf]
    simp [or_assoc]

private def root (u : Pt) (g : T) : Prop :=
  HilbertSingularDecisionAux.evalPolyClear g
    ((u.1.num,u.1.den),(u.2.num,u.2.den)) = 0

private lemma root_iff (u : Pt) (g : T) : root u g ↔ ev g u = 0 := by
  have e := HilbertSingularDecisionAux.evalPolyClear_eq_zero_iff g
    ((u.1.num,u.1.den),(u.2.num,u.2.den)) ⟨u.1.pos,u.1.reduced⟩ ⟨u.2.pos,u.2.reduced⟩
  rw [HilbertSingularDecisionAux.mkRatSafe_rat,HilbertSingularDecisionAux.mkRatSafe_rat] at e
  exact e

private noncomputable def table (x : T × T) (e : ElimPair) : List Pt := by
  classical
  exact (findSmoothInBox x.1 (pairWeight e)).filter fun u => decide (root u x.2)

private lemma tableP : Primrec₂ table := by
  classical
  have h : PrimrecRel root := by
    have hpt : Primrec (fun p : Pt × T =>
        ((p.1.1.num, p.1.1.den), (p.1.2.num, p.1.2.den))) :=
      Primrec.pair
        (Primrec.pair (primrec_rat_num.comp (Primrec.fst.comp Primrec.fst))
          (primrec_rat_den.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (primrec_rat_num.comp (Primrec.snd.comp Primrec.fst))
          (primrec_rat_den.comp (Primrec.snd.comp Primrec.fst)))
    exact Primrec.eq.comp (HilbertSingularDecisionAux.primrec_evalPolyClear.comp Primrec.snd hpt)
      (Primrec.const (0 : ℤ))
  exact ((PrimrecRel.listFilter h).comp
    (primrec_findSmoothInBox.comp (Primrec.fst.comp Primrec.fst) (primrec_pairWeight.comp Primrec.snd))
    (Primrec.snd.comp Primrec.fst)).to₂

private def ok (x : T × T) (e : ElimPair) :=
  elimOk 0 x.1 x.2 e.1 ∧ elimOk 1 x.1 x.2 e.2

private lemma search : ∃ f : (T × T) →. List Pt, Partrec f ∧
    ∀ l g, Irreducible (q l) → (¬ q l ∣ q g) → ∃ e, table (l,g) e ∈ f (l,g) ∧ ok (l,g) e := by
  classical
  let dec (n : ℕ) := (Encodable.decode (α := ElimPair) n).getD default
  have hd : Primrec dec := Primrec.option_getD_default.comp Primrec.decode
  let test (x : T × T) (n : ℕ) :=
    if ok x (dec n) then some (table x (dec n)) else none
  have ho : PrimrecPred (fun y : (T × T) × ℕ => ok y.1 (dec y.2)) :=
    ((primrec_elimOk 0).comp (Primrec.pair Primrec.fst (Primrec.fst.comp (hd.comp Primrec.snd)))).and
      ((primrec_elimOk 1).comp (Primrec.pair Primrec.fst (Primrec.snd.comp (hd.comp Primrec.snd))))
  have ht : Primrec₂ test := (Primrec.ite ho
    (Primrec.option_some.comp (tableP.comp Primrec.fst (hd.comp Primrec.snd)))
    (Primrec.const none)).to₂
  refine ⟨_,Partrec.rfindOpt ht.to_comp,?_⟩
  intro l g hi hn
  obtain ⟨w,a,b,h₁,h₂⟩ := exists_elim_cert hi hn 0
  obtain ⟨z,c,d,h₃,h₄⟩ := exists_elim_cert hi hn 1
  let e : ElimPair := ((w,a,b),(z,c,d))
  have he : ok (l,g) e := ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  have dom : (Nat.rfindOpt (test (l,g))).Dom := by
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Encodable.encode e,table (l,g) e,?_⟩
    have hdec : dec (Encodable.encode e) = e := by
      unfold dec
      rw [Encodable.encodek]
      rfl
    simp [test,hdec,he]
  have hm := Part.get_mem dom
  obtain ⟨n,hn'⟩ := Nat.rfindOpt_spec hm
  unfold test at hn'
  split at hn'
  next h =>
    have eq := Option.some.inj (Option.mem_def.mp hn')
    exact ⟨dec n,eq.symm ▸ hm,h⟩
  next => simp at hn'

private lemma table_spec {l g : T} {e : ElimPair} (h : ok (l,g) e) :
    (table (l,g) e).Nodup ∧ ∀ u, u ∈ table (l,g) e ↔
      (u ∈ Z l ∧ ¬ bad l u) ∧ ev g u = 0 := by
  classical
  constructor
  · unfold table findSmoothInBox
    apply List.Nodup.filter
    apply List.Nodup.filter
    exact HilbertEnumeration.enumerate_nodup _ _
  intro u
  simp only [table,List.mem_filter,decide_eq_true_eq,root_iff]
  constructor
  · exact fun hu => ⟨mem_findSmoothInBox_sound hu.1,hu.2⟩
  · rintro ⟨⟨hz,hb⟩,hg⟩
    have hx := eval_bound_of_elimOk (u := u) h.1 hz hg
    have hy := eval_bound_of_elimOk (u := u) h.2 hz hg
    exact ⟨mem_findSmoothInBox_of_box hz hb
      (hx.1.trans (le_max_left _ _)) (hx.2.trans (le_max_left _ _))
      (hy.1.trans (le_max_right _ _)) (hy.2.trans (le_max_right _ _)),hg⟩

end Conjectures.CenterManuscripts.GenusOnePullbackProof

open Conjectures.CenterManuscripts.GenusOnePullbackProof

theorem Conjectures.CenterManuscripts.GenusOnePullbackTable : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let S := fun l => {u : ℚ × ℚ | u ∈ Z l ∧ ¬ bad l u}; let W := fun (a b : ℚ) => (⟨0,0,0,a,b⟩ : WeierstrassCurve ℚ); let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); let ev := fun l (u : ℚ × ℚ) => MvPolynomial.aeval ![u.1,u.2] (poly l); let D := ℚ × ℚ × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let good := fun l (t : D) => let a := t.1; let b := t.2.1; let r := q t.2.2.1; let s := q t.2.2.2.1; let d := q t.2.2.2.2; (W a b).IsElliptic ∧ ¬ (q l ∣ d) ∧ (∀ c : ℚ, ¬ (q l ∣ r - MvPolynomial.C c * d)) ∧ q l ∣ s^2*d - (r^3 + MvPolynomial.C a*r*d^2 + MvPolynomial.C b*d^3); let hit := fun l (t : D) (v : List ℚ) => {u : ℚ × ℚ | u ∈ S l ∧ (ev t.2.2.2.2 u = 0 ∨ ev t.2.2.1 u / ev t.2.2.2.2 u ∈ v)}; ∃ g : List (ℤ × ℕ × ℕ) × D × List ℚ →. List (ℚ × ℚ), Partrec g ∧ ∀ l, one l → ∀ t : D, good l t → ∀ v, ∃ w ∈ g (l,t,v), w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ hit l t v)) := by
  intro poly Z absq high K par one bad S W q ev D good hit
  obtain ⟨f,hf,hs⟩ := search
  refine ⟨fun x => f (prepare x),hf.comp prepareP.to_comp,?_⟩
  intro l hl t ht v
  let r := t.2.2.1
  let d := t.2.2.2.2
  have hi := absq_imp_irred hl.1
  have hn := collect_ndvd (r := r) (d := d)
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi) ht.2.2.1 v d ht.2.1
  obtain ⟨e,hm,he⟩ := hs l (collect r d v d) hi hn
  obtain ⟨hnd,hmem⟩ := table_spec he
  refine ⟨table (l,collect r d v d) e,hm,hnd,?_⟩
  intro u
  rw [hmem,collect_eval]
  change _ ↔ (u ∈ Z l ∧ ¬ bad l u) ∧ (ev d u = 0 ∨ ev r u / ev d u ∈ v)
  apply and_congr_right
  intro _
  by_cases hd : ev d u = 0
  · exact iff_of_true (Or.inl hd) (Or.inl hd)
  rw [or_iff_right hd,or_iff_right hd]
  constructor
  · rintro ⟨c,hc,h⟩
    rwa [(div_eq_iff hd).mpr h]
  · intro h
    exact ⟨_,h,(div_eq_iff hd).mp rfl⟩

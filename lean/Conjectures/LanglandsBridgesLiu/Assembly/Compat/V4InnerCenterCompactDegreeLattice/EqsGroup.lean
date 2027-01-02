-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.EqsGroup.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 0320c72803967a5d1fd3635732094ad083995b4af62da0a42efad20d5dca6b36.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section EqsSubgroup

/-- Two-variable integer equation transfer: if `f ∈ (ZMod p)[Z ⊕ Z]` vanishes on `G(B) × G(B)`,
then it vanishes on any pair `(x, y)` of invertible matrices over any char-`p` field `E`
satisfying the defining integer equations `S`. -/
lemma int_eqs_van2 (p n : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {B : Type*} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    {E : Type*} [Field E] [CharP E p]
    {f : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) (ZMod p)}
    (hf : ∀ x ∈ G, ∀ y ∈ G,
      eval₂ (ZMod.castHom (dvd_refl p) B) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) f = 0)
    {x y : (Matrix (Fin n) (Fin n) E)ˣ}
    (hx : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat x.val x.inv) q = 0)
    (hy : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat y.val y.inv) q = 0) :
    eval₂ (ZMod.castHom (dvd_refl p) E) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) f = 0 := by
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  let σ := (Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)
  let S0 : Set (MvPolynomial σ (ZMod p)) :=
    (rename Sum.inl '' ((MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n)) ∪
    (rename Sum.inr '' ((MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n))
  let I0 : Ideal (MvPolynomial σ (ZMod p)) := Ideal.span S0
  let JB : Ideal (MvPolynomial σ B) := I0.map (MvPolynomial.map (algebraMap (ZMod p) B))
  have hvan : MvPolynomial.map (algebraMap (ZMod p) B) f ∈
      MvPolynomial.vanishingIdeal B (MvPolynomial.zeroLocus B JB) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    have hunit : ∀ (emb : (Bool × Fin n × Fin n) → σ),
        (∀ q ∈ matrixUnitEqs (ZMod p) n, rename emb q ∈ S0) →
        ∃ g : (Matrix (Fin n) (Fin n) B)ˣ, cdMat g.val g.inv = a ∘ emb := fun emb hemb => by
      apply mem_zeroLocus_matrixUnitEqs
      rintro _ ⟨i, j, rfl | rfl⟩
      · have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B) (rename emb
          ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0))))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (hemb _ ⟨i, j, Or.inl rfl⟩)))
        by_cases hij : i = j <;>
          simpa [aeval_eq_eval, eval_map, eval₂_rename, map_sub, map_sum, map_mul, hij] using h0
      · have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B) (rename emb
          ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0))))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (hemb _ ⟨i, j, Or.inr rfl⟩)))
        by_cases hij : i = j <;>
          simpa [aeval_eq_eval, eval_map, eval₂_rename, map_sub, map_sum, map_mul, hij] using h0
    obtain ⟨gx, hgx⟩ := hunit Sum.inl fun q hq => Or.inl ⟨q, Or.inr hq, rfl⟩
    obtain ⟨gy, hgy⟩ := hunit Sum.inr fun q hq => Or.inr ⟨q, Or.inr hq, rfl⟩
    have hmemG : ∀ (g : (Matrix (Fin n) (Fin n) B)ˣ) (emb : (Bool × Fin n × Fin n) → σ),
        cdMat g.val g.inv = a ∘ emb →
        (∀ q ∈ S, rename emb (MvPolynomial.map (Int.castRingHom (ZMod p)) q) ∈ S0) →
        g ∈ G := fun g emb hge hemb => (hS g).mpr fun q hq => by
      have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B)
        (rename emb (MvPolynomial.map (Int.castRingHom (ZMod p)) q)))
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (hemb q hq)))
      rw [aeval_eq_eval, eval_map, eval₂_rename, hge.symm, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)] at h0
      exact h0
    have hgxG : gx ∈ G := hmemG gx Sum.inl hgx fun q hq => Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
    have hgyG : gy ∈ G := hmemG gy Sum.inr hgy fun q hq => Or.inr ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
    have ha_eq : a = Sum.elim (cdMat gx.val gx.inv) (cdMat gy.val gy.inv) := by
      funext w; cases w with
      | inl z => exact (congrFun hgx z).symm
      | inr z => exact (congrFun hgy z).symm
    rw [aeval_eq_eval, eval_map, ha_eq]
    exact hf gx hgxG gy hgyG
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨m, hm⟩ := hvan
  have hfm : f ^ m ∈ I0 := retract_ideal_map (L := ZMod p) (B := B) (by rwa [map_pow])
  let φ := eval₂Hom (algebraMap (ZMod p) E) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv))
  have hev0 : ∀ q ∈ I0, φ q = 0 := fun q hq => by
    refine Submodule.span_induction ?_ φ.map_zero
      (fun a b _ _ ha hb => by rw [φ.map_add, ha, hb, add_zero])
      (fun c a _ ha => by change φ (c * a) = 0; rw [φ.map_mul, ha, mul_zero]) hq
    have hside : ∀ (g : (Matrix (Fin n) (Fin n) E)ˣ)
        (hg : ∀ s ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) s = 0)
        (emb : (Bool × Fin n × Fin n) → σ),
        (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) ∘ emb = cdMat g.val g.inv →
        ∀ r ∈ (MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n,
        φ (rename emb r) = 0 := fun g hg emb hemb r hr => by
      change eval₂ (algebraMap (ZMod p) E) _ (rename emb r) = 0
      rw [eval₂_rename, hemb]
      rcases hr with ⟨s, hs, rfl⟩ | hu
      · rw [eval₂_map, RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p)))
          (Int.castRingHom E)]
        exact hg s hs
      · rcases hu with ⟨i, j, rfl | rfl⟩
        · have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) g.val_inv
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          by_cases hij : i = j <;>
            simpa [cdMat, map_sub, map_sum, map_mul, eval₂_X, hij] using sub_eq_zero.mpr h
        · have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) g.inv_val
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          by_cases hij : i = j <;>
            simpa [cdMat, map_sub, map_sum, map_mul, eval₂_X, hij] using sub_eq_zero.mpr h
    rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact hside x hx Sum.inl rfl r hr
    · exact hside y hy Sum.inr rfl r hr
  have hp0 : (φ f) ^ m = 0 := by rw [← map_pow]; exact hev0 (f ^ m) hfm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hp0
  · exact (pow_eq_zero_iff hm0).mp hp0

/-- The matrices over any char-`p` field `E` satisfying the defining integer equations `S` of `G`
form a subgroup of `GL_n(E)`. -/
def eqsSubgroup (p n : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {B : Type*} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (E : Type*) [Field E] [CharP E p] : Subgroup (Matrix (Fin n) (Fin n) E)ˣ where
  carrier := {g | ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0}
  one_mem' := fun q hq => by
    have h1B : eval₂ (Int.castRingHom B) (cdMat (1 : Matrix (Fin n) (Fin n) B) 1) q = 0 :=
      (hS 1).mp G.one_mem q hq
    have hc0 : eval₂ (Int.castRingHom (ZMod p))
        (cdMat (1 : Matrix (Fin n) (Fin n) (ZMod p)) 1) q = 0 := by
      have hB : eval₂ (Int.castRingHom B) (cdMat (1 : Matrix (Fin n) (Fin n) B) 1) q =
          ZMod.castHom (dvd_refl p) B
            (eval₂ (Int.castRingHom (ZMod p)) (cdMat (1 : Matrix (Fin n) (Fin n) (ZMod p)) 1) q) := by
        rw [hom_eval₂, RingHom.ext_int ((ZMod.castHom (dvd_refl p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)]
        congr 1; funext ⟨bl, i, j⟩; cases bl <;> by_cases hij : i = j <;> simp [cdMat, Matrix.one_apply, hij]
      exact (ZMod.castHom (dvd_refl p) B).injective (by rw [map_zero, ← hB, h1B])
    have hE : eval₂ (Int.castRingHom E) (cdMat (1 : Matrix (Fin n) (Fin n) E) 1) q =
        ZMod.castHom (dvd_refl p) E
          (eval₂ (Int.castRingHom (ZMod p)) (cdMat (1 : Matrix (Fin n) (Fin n) (ZMod p)) 1) q) := by
      rw [hom_eval₂, RingHom.ext_int ((ZMod.castHom (dvd_refl p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
      congr 1; funext ⟨bl, i, j⟩; cases bl <;> by_cases hij : i = j <;> simp [cdMat, Matrix.one_apply, hij]
    change eval₂ (Int.castRingHom E) (cdMat (1 : Matrix (Fin n) (Fin n) E) 1) q = 0
    rw [hE, hc0, map_zero]
  inv_mem' := fun {x} hx q hq => by
    let swap : (Bool × Fin n × Fin n) → MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
      fun ⟨bl, i, j⟩ => X (!bl, i, j)
    let f : MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
      bind₁ swap (MvPolynomial.map (Int.castRingHom (ZMod p)) q)
    have hvan : ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f = 0 := fun g hg => by
      have hev : eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f =
          eval₂ (Int.castRingHom B) (cdMat g⁻¹.val g⁻¹.inv) q := by
        letI : Algebra (ZMod p) B := ZMod.algebra B p
        change aeval (cdMat g.val g.inv) (bind₁ swap (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
        rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
          RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)]
        congr 1; funext ⟨bl, i, j⟩; cases bl <;> simp [swap, cdMat]
      rw [hev]; exact (hS g⁻¹).mp (G.inv_mem hg) q hq
    have hevE : eval₂ (ZMod.castHom (dvd_refl p) E) (cdMat x.val x.inv) f =
        eval₂ (Int.castRingHom E) (cdMat x⁻¹.val x⁻¹.inv) q := by
      letI : Algebra (ZMod p) E := ZMod.algebra E p
      change aeval (cdMat x.val x.inv) (bind₁ swap (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
      rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
      congr 1; funext ⟨bl, i, j⟩; cases bl <;> simp [swap, cdMat]
    rw [← hevE]
    exact int_eqs_van p n hS hvan hx
  mul_mem' := fun {x y} hx hy q hq => by
    let σ := (Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)
    let mulSub : (Bool × Fin n × Fin n) → MvPolynomial σ (ZMod p) := fun ⟨bl, i, j⟩ =>
      if bl then ∑ k : Fin n, X (Sum.inl (true, i, k)) * X (Sum.inr (true, k, j))
      else ∑ k : Fin n, X (Sum.inr (false, i, k)) * X (Sum.inl (false, k, j))
    let f : MvPolynomial σ (ZMod p) :=
      bind₁ mulSub (MvPolynomial.map (Int.castRingHom (ZMod p)) q)
    have hvan : ∀ g ∈ G, ∀ h ∈ G,
        eval₂ (ZMod.castHom (dvd_refl p) B) (Sum.elim (cdMat g.val g.inv) (cdMat h.val h.inv)) f = 0 :=
      fun g hg h hh => by
        have hev : eval₂ (ZMod.castHom (dvd_refl p) B) (Sum.elim (cdMat g.val g.inv) (cdMat h.val h.inv)) f =
            eval₂ (Int.castRingHom B) (cdMat (g * h).val (g * h).inv) q := by
          letI : Algebra (ZMod p) B := ZMod.algebra B p
          change aeval _ (bind₁ mulSub (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
          rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
            RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B)]
          congr 1; funext ⟨bl, i, j⟩
          cases bl
          · have hi : (g * h).inv = h.inv * g.inv := congrArg Units.val (mul_inv_rev g h)
            simp [mulSub, cdMat, hi, Matrix.mul_apply, map_sum, map_mul]
          · simp [mulSub, cdMat, Matrix.mul_apply, map_sum, map_mul]
        rw [hev]; exact (hS (g * h)).mp (G.mul_mem hg hh) q hq
    have hevE : eval₂ (ZMod.castHom (dvd_refl p) E) (Sum.elim (cdMat x.val x.inv) (cdMat y.val y.inv)) f =
        eval₂ (Int.castRingHom E) (cdMat (x * y).val (x * y).inv) q := by
      letI : Algebra (ZMod p) E := ZMod.algebra E p
      change aeval _ (bind₁ mulSub (MvPolynomial.map (Int.castRingHom (ZMod p)) q)) = _
      rw [aeval_bind₁, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)]
      congr 1; funext ⟨bl, i, j⟩
      cases bl
      · have hi : (x * y).inv = y.inv * x.inv := congrArg Units.val (mul_inv_rev x y)
        simp [mulSub, cdMat, hi, Matrix.mul_apply, map_sum, map_mul]
      · simp [mulSub, cdMat, Matrix.mul_apply, map_sum, map_mul]
    rw [← hevE]
    exact int_eqs_van2 p n hS hvan hx hy

end EqsSubgroup

section ValuationBridge

/-- Convert a rank-1 discrete valuation into a `WithZero (Multiplicative ℤ)`-valued valuation. -/
def ordValuation {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] : Valuation K (WithZero (Multiplicative ℤ)) where
  toFun x := open Classical in
    if hx : x = 0 then 0 else WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx))
  map_zero' := dif_pos rfl
  map_one' := by
    rw [dif_neg one_ne_zero]
    have : Units.mk0 (1 : K) one_ne_zero = 1 := Units.ext rfl
    rw [this, LB4Liuxiv.DiscreteValuationOrder.ord_one, neg_zero, WithZero.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy, ← WithZero.exp_add]
        have hm : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
        rw [hm, LB4Liuxiv.DiscreteValuationOrder.ord_mul, neg_add]
  map_add_le_max' x y := by
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [dif_neg hxy]
      by_cases hx : x = 0
      · rw [dif_pos hx]; simp only [hx, zero_add] at hxy ⊢
        rw [dif_neg hxy]; exact le_max_right _ _
      · by_cases hy : y = 0
        · rw [dif_pos hy]; simp only [hy, add_zero] at hxy ⊢
          rw [dif_neg hxy]; exact le_max_left _ _
        · rw [dif_neg hx, dif_neg hy]
          have h := v.map_add x y
          change v (Units.mk0 (x + y) hxy).val ≤ max (v (Units.mk0 x hx).val) (v (Units.mk0 y hy).val) at h
          rw [← LB4Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 (x + y) hxy),
            ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 x hx),
            ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 y hy)] at h
          rcases le_max_iff.mp h with h1 | h2
          · refine le_max_of_le_left (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
            exact (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge.mp h1
          · refine le_max_of_le_right (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
            exact (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge.mp h2

lemma ordValuation_le_iff {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (x : K) (n : ℤ) :
    ordValuation v x ≤ WithZero.exp n ↔
      v x ≤ (Valuation.IsRankOneDiscrete.generator v : Γ) ^ (-n) := by
  by_cases hx : x = 0
  · simp [ordValuation, hx]
  · rw [show ordValuation v x = WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx)) from
      dif_neg hx, WithZero.exp_le_exp]
    rw [show v x = v (Units.mk0 x hx).val from rfl,
      ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 x hx),
      (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge]
    exact neg_le (a := LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx)) (b := n)

lemma ordValuation_le_ordValuation_iff {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (x y : K) :
    ordValuation v x ≤ ordValuation v y ↔ v x ≤ v y := by
  by_cases hx : x = 0
  · simp [ordValuation, hx]
  · by_cases hy : y = 0
    · simp [ordValuation, hx, hy, Valuation.zero_iff]
    · rw [show ordValuation v x = WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx)) from
        dif_neg hx,
        show ordValuation v y = WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 y hy)) from
        dif_neg hy, WithZero.exp_le_exp]
      rw [show v x = v (Units.mk0 x hx).val from rfl,
        show v y = v (Units.mk0 y hy).val from rfl,
        ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 x hx),
        ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v (Units.mk0 y hy),
        (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti v).le_iff_ge]
      exact neg_le_neg_iff (a := LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 x hx))
        (b := LB4Liuxiv.DiscreteValuationOrder.ord v (Units.mk0 y hy))

/-- Strict ultrametric sum bound. -/
lemma val_sum_lt {R Γ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation R Γ) (s : Finset ι) (f : ι → R) {mv : Γ} (hmv : 0 < mv)
    (hf : ∀ i ∈ s, val (f i) < mv) : val (∑ i ∈ s, f i) < mv := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hmv
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (val.map_add _ _).trans_lt (max_lt
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Archimedean bound on the completion of a valuation of an algebraic closure extending a
rank-1 discrete valuation. -/
lemma archimedean_completion_alg {F : Type*} [Field F]
    (v : ValuationSubring F) [v.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = v)
    (πF : Fˣ) (hπF : LB4Liuxiv.DiscreteValuationOrder.ord v.valuation πF = 1)
    (x : V.valuation.Completion) (hx : x ≠ 0) :
    let γ := Valued.v (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) πF.val)) :
      V.valuation.Completion)
    ∃ m : ℕ, γ ^ m < Valued.v x ∧ Valued.v x < γ ^ (-(m : ℤ)) := by
  intro γ
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let inc : B →+* E :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  have hinc_v : ∀ b : B, Valued.v (inc b) = V.valuation b := fun b =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation b)
  have hγ_eq : γ = V.valuation (algebraMap F B πF.val) := hinc_v _
  have hγ_pos : 0 < γ := by
    rw [hγ_eq, zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact (map_ne_zero (algebraMap F B)).mpr πF.ne_zero
  have hπF_lt : v.valuation πF.val < 1 :=
    (LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff v.valuation πF).mp (by omega)
  have hγ_lt1 : γ < 1 := by
    rw [hγ_eq]
    have hB_le : V.valuation (algebraMap F B πF.val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change πF.val ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hπF_lt.le)
    have hB_ne : V.valuation (algebraMap F B πF.val) ≠ 1 := fun he => by
      have hinv : v.valuation πF.val⁻¹ ≤ 1 := (v.valuation_le_one_iff _).mpr (by
        rw [← hcomap]; change algebraMap F B πF.val⁻¹ ∈ V
        rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀, he, inv_one])
      rw [map_inv₀] at hinv
      exact hπF_lt.not_ge ((inv_le_one_iff₀.mp hinv).resolve_left (by simp [Valuation.zero_iff, πF.ne_zero]))
    exact lt_of_le_of_ne hB_le hB_ne
  have hpow_eq : ∀ y : Fˣ,
      V.valuation (algebraMap F B y.val) = γ ^ LB4Liuxiv.DiscreteValuationOrder.ord v.valuation y := fun y => by
    let n : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord v.valuation y
    have hunit_ord : LB4Liuxiv.DiscreteValuationOrder.ord v.valuation (y * πF⁻¹ ^ n) = 0 := by
      rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow,
        LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπF]
      dsimp [n]; ring
    have hle1 : v.valuation (y * πF⁻¹ ^ n).val ≤ 1 :=
      (LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff v.valuation _).mp (by omega)
    have hle2 : v.valuation ((y * πF⁻¹ ^ n)⁻¹).val ≤ 1 :=
      (LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff v.valuation _).mp (by
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv, hunit_ord]; norm_num)
    have hBle1 : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change _ ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hle1)
    have hBle2 : V.valuation (algebraMap F B ((y * πF⁻¹ ^ n)⁻¹).val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change _ ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hle2)
    have hBeq1 : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) = 1 := by
      apply le_antisymm hBle1
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀] at hBle2
      have hne : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap F B)).mpr (y * πF⁻¹ ^ n).ne_zero)
      exact (inv_le_one₀ (zero_lt_iff.mpr hne)).mp hBle2
    have hsplit : algebraMap F B (y * πF⁻¹ ^ n).val =
        algebraMap F B y.val * (algebraMap F B πF.val)⁻¹ ^ n := by
      simp [Units.val_mul, map_mul, map_zpow₀, map_inv₀]
    rw [hsplit, map_mul, map_zpow₀, map_inv₀, ← hγ_eq] at hBeq1
    have := congrArg (· * γ ^ n) hBeq1
    have hgn : γ ^ n ≠ 0 := zpow_ne_zero n hγ_pos.ne'
    simpa [mul_assoc, inv_zpow, inv_mul_cancel₀ hgn] using this
  -- Approximate x by b ∈ B with same valuation.
  have hvx_ne : Valued.v x ≠ 0 := by simpa [Valuation.zero_iff] using hx
  have hnhd : {z : E | Valued.v (z - x) < Valued.v x} ∈ nhds x :=
    Valued.mem_nhds.mpr ⟨Units.mk0 (Valued.v.restrict x)
      (ne_of_gt ((Valued.v.restrict_pos_iff x).mpr (zero_lt_iff.mpr hvx_ne))),
      fun _ h => Valued.v.restrict_lt_iff.mp h⟩
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open
    isOpen_interior ⟨x, mem_interior_iff_mem_nhds.mpr hnhd⟩
  have hsub : Valued.v ((y : E) - x) < Valued.v x := interior_subset hy
  let b : B := (WithVal.equiv V.valuation) y
  have hb_eq : V.valuation b = Valued.v x := by
    have h1 : (y : E) = inc b := rfl
    have heq : Valued.v (y : E) = Valued.v x := by
      rw [show (y : E) = ((y : E) - x) + x by ring]
      rw [val_add_eq_right Valued.v hsub]
    rwa [h1, hinc_v] at heq
  have hb_ne : b ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hb_eq; exact hvx_ne hb_eq.symm
  -- Minimal polynomial of b over F: ∑ a_j b^j = 0 implies two distinct terms have equal max valuation.
  let P : Polynomial F := minpoly F b
  have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  have hP_ev : ∑ j ∈ P.support, algebraMap F B (P.coeff j) * b ^ j = 0 := by
    have h0 := minpoly.aeval F b
    rw [Polynomial.aeval_eq_sum_range] at h0
    rw [← h0]
    calc ∑ j ∈ P.support, algebraMap F B (P.coeff j) * b ^ j
        = ∑ j ∈ P.support, P.coeff j • b ^ j :=
          Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
      _ = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • b ^ j :=
          Finset.sum_subset (fun j hj => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj)))
            fun j _ hj => by rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
  have hex_pair : ∃ j k : ℕ, j ∈ P.support ∧ k ∈ P.support ∧ j < k ∧
      V.valuation (algebraMap F B (P.coeff j) * b ^ j) =
      V.valuation (algebraMap F B (P.coeff k) * b ^ k) := by
    have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
    let Mval := P.support.image fun j => V.valuation (algebraMap F B (P.coeff j) * b ^ j)
    let mv := Mval.max' (hne.image _)
    obtain ⟨j0, hj0, hmv⟩ := Finset.mem_image.mp (Finset.max'_mem Mval (hne.image _))
    have hmv_pos : 0 < mv := by
      change 0 < Mval.max' (hne.image _)
      rw [← hmv, zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact mul_ne_zero ((map_ne_zero _).mpr (Polynomial.mem_support_iff.mp hj0)) (pow_ne_zero _ hb_ne)
    by_contra! huniq
    have hrest : V.valuation (∑ j ∈ P.support.erase j0, algebraMap F B (P.coeff j) * b ^ j) < mv :=
      val_sum_lt V.valuation (P.support.erase j0) _ hmv_pos fun j hj => by
        have hj' := (Finset.mem_erase.mp hj).2
        exact lt_of_le_of_ne (Finset.le_max' Mval _ (Finset.mem_image.mpr ⟨j, hj', rfl⟩))
          fun he => by
            rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
            · exact huniq j j0 hj' hj0 hlt (he.trans hmv.symm)
            · exact huniq j0 j hj0 hj' hgt (hmv.trans he.symm)
    have hsum_eq : algebraMap F B (P.coeff j0) * b ^ j0 +
        ∑ j ∈ P.support.erase j0, algebraMap F B (P.coeff j) * b ^ j = 0 :=
      (Finset.add_sum_erase P.support (fun j => algebraMap F B (P.coeff j) * b ^ j) hj0).trans hP_ev
    have hbad : V.valuation (algebraMap F B (P.coeff j0) * b ^ j0) =
        V.valuation (∑ j ∈ P.support.erase j0, algebraMap F B (P.coeff j) * b ^ j) := by
      rw [eq_neg_of_add_eq_zero_left hsum_eq, V.valuation.map_neg]
    rw [hmv] at hbad
    exact hrest.ne hbad.symm
  obtain ⟨j, k, hj, hk, hjk, heq⟩ := hex_pair
  simp only [map_mul, map_pow] at heq
  have hbk_pos : 0 < k - j := by omega
  have hck : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have hcj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hbpow : V.valuation b ^ (k - j) =
      V.valuation (algebraMap F B (P.coeff j * (P.coeff k)⁻¹)) := by
    have hvck : V.valuation (algebraMap F B (P.coeff k)) ≠ 0 := by
      simpa [Valuation.zero_iff] using (map_ne_zero (algebraMap F B)).mpr hck
    have hvb : V.valuation b ≠ 0 := by simpa [Valuation.zero_iff] using hb_ne
    rw [map_mul, map_inv₀, map_mul, map_inv₀, eq_comm]
    have hkj_eq : V.valuation b ^ k = V.valuation b ^ j * V.valuation b ^ (k - j) := by
      rw [← pow_add, show j + (k - j) = k by omega]
    rw [hkj_eq] at heq
    have heq' : V.valuation (algebraMap F B (P.coeff j)) * V.valuation b ^ j =
        (V.valuation (algebraMap F B (P.coeff k)) * V.valuation b ^ (k - j)) * V.valuation b ^ j := by
      rw [heq]; ac_rfl
    have h1 : V.valuation (algebraMap F B (P.coeff j)) =
        V.valuation (algebraMap F B (P.coeff k)) * V.valuation b ^ (k - j) :=
      mul_right_cancel₀ (pow_ne_zero j hvb) heq'
    rw [h1, mul_comm _ (V.valuation b ^ (k - j)), mul_assoc, mul_inv_cancel₀ hvck, mul_one]
  let qF : Fˣ := Units.mk0 (P.coeff j * (P.coeff k)⁻¹) (mul_ne_zero hcj (inv_ne_zero hck))
  let t : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord v.valuation qF
  have hbpow_g : V.valuation b ^ (k - j) = γ ^ t := hbpow.trans (hpow_eq qF)
  let m : ℕ := t.natAbs + 1
  refine ⟨m, ?_, ?_⟩
  · rw [← hb_eq]
    by_contra hge; push Not at hge
    have hp : V.valuation b ^ (k - j) ≤ (γ ^ m) ^ (k - j) := pow_le_pow_left' hge _
    rw [hbpow_g, ← pow_mul, ← zpow_natCast] at hp
    have hle_t := (zpow_right_strictAnti₀ hγ_pos hγ_lt1).le_iff_ge.mp hp
    have hkj1 : (1 : ℤ) ≤ ((k - j : ℕ) : ℤ) := by exact_mod_cast hbk_pos
    have ht_le : t ≤ (t.natAbs : ℤ) := by
      have := le_abs_self t; rwa [Int.abs_eq_natAbs] at this
    have hle_z : ((m * (k - j) : ℕ) : ℤ) ≤ t := by exact_mod_cast hle_t
    dsimp [m] at hle_z; push_cast at hle_z
    rw [Int.abs_eq_natAbs] at hle_z
    have hprod_ge : ((t.natAbs : ℤ) + 1) ≤ ((t.natAbs : ℤ) + 1) * ((k - j : ℕ) : ℤ) :=
      le_mul_of_one_le_right (by positivity) hkj1
    linarith
  · rw [← hb_eq]
    by_contra hle; push Not at hle
    have hp : (γ ^ (-(m : ℤ))) ^ (k - j) ≤ V.valuation b ^ (k - j) := pow_le_pow_left' hle _
    rw [hbpow_g, ← zpow_natCast, ← zpow_mul] at hp
    have hle_t := (zpow_right_strictAnti₀ hγ_pos hγ_lt1).le_iff_ge.mp hp
    have hkj1 : (1 : ℤ) ≤ ((k - j : ℕ) : ℤ) := by exact_mod_cast hbk_pos
    have ht_ge : -(t.natAbs : ℤ) ≤ t := by
      have := neg_abs_le t; rwa [Int.abs_eq_natAbs] at this
    have hle_z : t ≤ -(m : ℤ) * ((k - j : ℕ) : ℤ) := hle_t
    dsimp [m] at hle_z; push_cast at hle_z
    rw [Int.abs_eq_natAbs] at hle_z
    have hprod_ge : ((t.natAbs : ℤ) + 1) ≤ ((t.natAbs : ℤ) + 1) * ((k - j : ℕ) : ℤ) :=
      le_mul_of_one_le_right (by positivity) hkj1
    linarith

end ValuationBridge

end ICCDL

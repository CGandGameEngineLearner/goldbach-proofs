-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.ModelExtend.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 1ed8321b14506ace4caf89fc826092af5aaef5f86bdd9044389133e62b529159.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4IntegralAutomorphismInnerNormalization
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ConstModel
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SeparableTorusRootExtraction
import Conjectures.LanglandsBridges.V4SplitModelScalarExtension

namespace V4UMPA
noncomputable section
open MvPolynomial

/-- Coordinate extraction `(b, i, j) ↦ x.val i j` or `x.inv i j` on `GL_n(R)`. -/
def matPt {R : Type} [CommRing R] {n : ℕ} (x : (Matrix (Fin n) (Fin n) R)ˣ)
    (i : Bool × Fin n × Fin n) : R :=
  if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2

/-- The vanishing ideal of a matrix subgroup `G ≤ GL_n(K)`. -/
def vanIdeal {K : Type} [Field K] {n : ℕ} (G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ) :
    Ideal (MvPolynomial (Bool × Fin n × Fin n) K) :=
  { carrier := {p | ∀ g ∈ G, MvPolynomial.eval (matPt g) p = 0}, add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg, add_zero]
    zero_mem' := fun _ _ => by simp
    smul_mem' := fun c {a} ha g hg => by rw [smul_eq_mul, map_mul, ha g hg, mul_zero] }

/-- Polynomial equations expressing `A * B = 1` and `B * A = 1` in `Bool × Fin n × Fin n`. -/
def unitEqs (K : Type) [CommRing K] (n : ℕ) :
    Finset (MvPolynomial (Bool × Fin n × Fin n) K) := by
  classical
  let eq1 : Finset (MvPolynomial (Bool × Fin n × Fin n) K) :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p =>
      (∑ k : Fin n, X (true, p.1, k) * X (false, k, p.2)) - C (if p.1 = p.2 then 1 else 0)
  let eq2 : Finset (MvPolynomial (Bool × Fin n × Fin n) K) :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p =>
      (∑ k : Fin n, X (false, p.1, k) * X (true, k, p.2)) - C (if p.1 = p.2 then 1 else 0)
  exact eq1 ∪ eq2

lemma mem_unitEqs_iff {K : Type} [CommRing K] {n : ℕ} (x : Bool × Fin n × Fin n → K) :
    (∀ p ∈ unitEqs K n, eval x p = 0) ↔
      ∃ g : (Matrix (Fin n) (Fin n) K)ˣ, matPt g = x := by
  classical
  constructor
  · intro hx
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x (true, i, j)
    let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x (false, i, j)
    have hAB : A * B = 1 := by
      ext i j
      have h := hx ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) -
        C (if i = j then (1 : K) else 0)) (by
          unfold unitEqs; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl ⟨(i, j), rfl⟩)
      simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at h
      simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using h
    have hBA : B * A = 1 := by
      ext i j
      have h := hx ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) -
        C (if i = j then (1 : K) else 0)) (by
          unfold unitEqs; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inr ⟨(i, j), rfl⟩)
      simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at h
      simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using h
    refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
    funext ⟨b, i, j⟩
    cases b <;> rfl
  · rintro ⟨g, rfl⟩ p hp
    unfold unitEqs at hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · have := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) g.val_inv
      simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]
      simpa [matPt, Matrix.mul_apply, Matrix.one_apply] using this
    · have := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) g.inv_val
      simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]
      simpa [matPt, Matrix.mul_apply, Matrix.one_apply] using this

lemma map_unitEqs {K E : Type} [CommRing K] [CommRing E] (f : K →+* E) (n : ℕ) :
    ∀ p ∈ unitEqs K n, MvPolynomial.map f p ∈ unitEqs E n := by
  classical
  intro p hp
  unfold unitEqs at hp ⊢
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
  rcases hp with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
  · refine Or.inl ⟨(i, j), ?_⟩
    simp only [map_sub, map_sum, map_mul, map_X, map_C, apply_ite f, map_one, map_zero]
  · refine Or.inr ⟨(i, j), ?_⟩
    simp only [map_sub, map_sum, map_mul, map_X, map_C, apply_ite f, map_one, map_zero]

/-- Base change of vanishing ideal from an algebraically closed field `K₀` to ANY field `E`!
Purely elementary: Nullstellensatz on `K₀` gives `vanIdeal G₀ ⊆ vanIdeal G₁`, and a `K₀`-basis
of `E` gives `vanIdeal G₁ ⊆ Ideal.map (map f) (vanIdeal G₀)`. -/
theorem van_extend_of_algClosed
    {K₀ E : Type} [Field K₀] [IsAlgClosed K₀] [Field E] (f : K₀ →+* E)
    {n : ℕ} (S_fin : Finset (MvPolynomial (Bool × Fin n × Fin n) K₀))
    (G₀ : Subgroup (Matrix (Fin n) (Fin n) K₀)ˣ)
    (G₁ : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hG₀ : ∀ g, g ∈ G₀ ↔ ∀ p ∈ S_fin, eval (matPt g) p = 0)
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ p ∈ S_fin, eval₂ f (matPt g) p = 0) :
    vanIdeal G₁ = Ideal.map (MvPolynomial.map f) (vanIdeal G₀) := by
  classical
  letI : Algebra K₀ E := f.toAlgebra
  have hmap_mem : ∀ g ∈ G₀, ICv.mp f g ∈ G₁ := fun g hg =>
    (hG₁ _).mpr fun p hp => by
      have heq : matPt (ICv.mp f g) = f ∘ matPt g := by
        funext ⟨b, i, j⟩; cases b <;> simp [matPt, ICv.mp]
      rw [heq]
      change eval₂ (f.comp (RingHom.id K₀)) (fun i => f (matPt g i)) p = 0
      rw [← MvPolynomial.hom_eval₂]
      have h1 : eval (matPt g) p = 0 := (hG₀ g).mp hg p hp
      change f (eval (matPt g) p) = 0
      rw [h1, map_zero]
  apply le_antisymm
  · -- Reverse inclusion via a `K₀`-basis of `E`!
    intro P hP
    let e := Module.Basis.ofVectorSpace K₀ E
    letI : DecidableEq (Module.Basis.ofVectorSpaceIndex K₀ E) := Classical.decEq _
    -- Decompose `P` into `∑ α ∈ T, C (e α) * map f (c α)`.
    let T : Finset (Module.Basis.ofVectorSpaceIndex K₀ E) :=
      P.support.biUnion fun m => (e.repr (P.coeff m)).support
    let c : Module.Basis.ofVectorSpaceIndex K₀ E → MvPolynomial (Bool × Fin n × Fin n) K₀ :=
      fun α => ∑ m ∈ P.support, monomial m (e.repr (P.coeff m) α)
    have hP_eq : P = ∑ α ∈ T, C (e α) * MvPolynomial.map f (c α) := by
      have hcoeff : ∀ m, P.coeff m = ∑ α ∈ T, e α * f (e.repr (P.coeff m) α) := by
        intro m
        by_cases hm : m ∈ P.support
        · have hsum := (e.linearCombination_repr (P.coeff m)).symm
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
          have hsub : (e.repr (P.coeff m)).support ⊆ T :=
            fun α hα => Finset.mem_biUnion.mpr ⟨m, hm, hα⟩
          conv_lhs => rw [hsum]
          rw [Finset.sum_subset hsub (fun α _ hα => by
            rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Algebra.smul_def, mul_comm]; rfl
        · have h0 : P.coeff m = 0 := notMem_support_iff.mp hm
          simp [h0]
      ext m
      rw [coeff_sum, hcoeff m]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [coeff_C_mul, coeff_map]
      congr 1; congr 1
      dsimp only [c]; rw [coeff_sum]
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · simp [coeff_monomial]
        · intro m' _ hne; simp [coeff_monomial, hne]
        · intro h; exact (h hm).elim
      · have h0 : P.coeff m = 0 := notMem_support_iff.mp hm
        rw [h0, map_zero, Finsupp.zero_apply]
        exact (Finset.sum_eq_zero fun m' hm' => by
          have hne : m' ≠ m := fun h => hm (h ▸ hm')
          simp [coeff_monomial, hne]).symm
    have hc_mem : ∀ α ∈ T, c α ∈ vanIdeal G₀ := by
      intro α _ g hg
      have h0 : eval (matPt (ICv.mp f g)) P = 0 := hP (ICv.mp f g) (hmap_mem g hg)
      have heq_pt : matPt (ICv.mp f g) = f ∘ matPt g := by
        funext ⟨b, i, j⟩; cases b <;> simp [matPt, ICv.mp]
      rw [hP_eq, map_sum] at h0
      have hsum0 : ∑ β ∈ T, (eval (matPt g) (c β)) • e β = 0 := by
        convert h0 using 1
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, eval_C, heq_pt, eval_map]
        rw [Algebra.smul_def, mul_comm]; congr 1
        exact (MvPolynomial.hom_eval₂ (c β) (RingHom.id K₀) f (matPt g)).trans (by rfl)
      exact (linearIndependent_iff'.mp e.linearIndependent) T (fun β => eval (matPt g) (c β))
        hsum0 α ‹α ∈ T›
    rw [hP_eq]
    exact sum_mem fun α hα => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hc_mem α hα))
  · -- Forward inclusion via Hilbert's Nullstellensatz on `K₀`!
    rw [Ideal.map_le_iff_le_comap]
    let I₀ : Ideal (MvPolynomial (Bool × Fin n × Fin n) K₀) :=
      Ideal.span ((S_fin ∪ unitEqs K₀ n : Finset _) : Set _)
    have hzero_eq : MvPolynomial.zeroLocus K₀ I₀ = {x | ∃ g ∈ G₀, matPt g = x} := by
      ext x
      change (∀ p ∈ I₀, aeval x p = 0) ↔ ∃ g ∈ G₀, matPt g = x
      constructor
      · intro hx
        have hunit : ∀ p ∈ unitEqs K₀ n, eval x p = 0 := fun p hp => by
          have := hx p (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ hp)))
          simpa [aeval_def, eval₂_id] using this
        obtain ⟨g, rfl⟩ := (mem_unitEqs_iff x).mp hunit
        refine ⟨g, (hG₀ g).mpr fun p hp => ?_, rfl⟩
        have := hx p (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ hp)))
        simpa [aeval_def, eval₂_id] using this
      · rintro ⟨g, hg, rfl⟩ p hp
        have hkill : ∀ q ∈ I₀, eval (matPt g) q = 0 := fun q hq =>
          Submodule.span_induction
            (fun r hr => by
              rcases Finset.mem_union.mp hr with hr | hr
              · exact (hG₀ g).mp hg r hr
              · exact (mem_unitEqs_iff (matPt g)).mpr ⟨g, rfl⟩ r hr)
            (by simp)
            (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
            (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero])
            hq
        simpa [aeval_def, eval₂_id] using hkill p hp
    have hvan_eq : vanIdeal G₀ = I₀.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K₀) I₀, hzero_eq]
      ext p
      change (∀ g ∈ G₀, eval (matPt g) p = 0) ↔ ∀ x ∈ {x | ∃ g ∈ G₀, matPt g = x}, aeval x p = 0
      constructor
      · intro h x ⟨g, hg, hgx⟩; rw [← hgx]; simpa [aeval_def, eval₂_id] using h g hg
      · intro h g hg; simpa [aeval_def, eval₂_id] using h (matPt g) ⟨g, hg, rfl⟩
    intro p hp
    rw [hvan_eq] at hp
    obtain ⟨k, hk⟩ := hp
    change MvPolynomial.map f p ∈ vanIdeal G₁
    intro g hg
    have hkill : ∀ q ∈ I₀, eval (matPt g) (MvPolynomial.map f q) = 0 := fun q hq =>
      Submodule.span_induction
        (fun r hr => by
          rcases Finset.mem_union.mp hr with hr | hr
          · rw [eval_map]; exact (hG₁ g).mp hg r hr
          · exact (mem_unitEqs_iff (matPt g)).mpr ⟨g, rfl⟩ (MvPolynomial.map f r) (map_unitEqs f n r hr))
        (by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, map_mul, ha, mul_zero])
        hq
    have hpow0 : eval (matPt g) (MvPolynomial.map f p) ^ k = 0 := by
      rw [← map_pow, ← map_pow]; exact hkill (p ^ k) hk
    exact eq_zero_of_pow_eq_zero hpow0

/-- Conjugation polynomial action on `MvPolynomial (Bool × Fin n × Fin n) K` corresponding to
`g ↦ b * g * b⁻¹`. -/
def conjPoly {K : Type} [CommRing K] {n : ℕ} (b : (Matrix (Fin n) (Fin n) K)ˣ)
    (p : MvPolynomial (Bool × Fin n × Fin n) K) : MvPolynomial (Bool × Fin n × Fin n) K :=
  MvPolynomial.bind₁ (fun z : Bool × Fin n × Fin n =>
    if z.1 then
      ∑ u : Fin n, ∑ v : Fin n, C (b.val z.2.1 u * b.inv v z.2.2) * X (true, u, v)
    else
      ∑ u : Fin n, ∑ v : Fin n, C (b.val z.2.1 u * b.inv v z.2.2) * X (false, u, v)) p

lemma eval₂_conjPoly {K R : Type} [CommRing K] [CommRing R] {n : ℕ}
    (φ : K →+* R) (b : (Matrix (Fin n) (Fin n) K)ˣ)
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (p : MvPolynomial (Bool × Fin n × Fin n) K) :
    eval₂ φ (matPt g) (conjPoly b p) = eval₂ φ (matPt (ICv.mp φ b * g * (ICv.mp φ b)⁻¹)) p := by
  unfold conjPoly
  change MvPolynomial.eval₂Hom φ (matPt g) (MvPolynomial.bind₁ _ p) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  refine congrArg (fun f => eval₂ φ f p) (funext fun ⟨bl, i, j⟩ => ?_)
  cases bl
  · change eval₂ φ (matPt g) (∑ u : Fin n, ∑ v : Fin n,
      C (b.val i u * b.inv v j) * X (false, u, v)) =
      ((ICv.mp φ b) * g * (ICv.mp φ b)⁻¹).inv i j
    have hinv_eq : ((ICv.mp φ b) * g * (ICv.mp φ b)⁻¹).inv =
        (ICv.mp φ b).val * g.inv * (ICv.mp φ b).inv := by
      have h := congrArg Units.val (show ((ICv.mp φ b) * g * (ICv.mp φ b)⁻¹)⁻¹ =
        ICv.mp φ b * g⁻¹ * (ICv.mp φ b)⁻¹ by group)
      simp [Matrix.mul_assoc]
    rw [hinv_eq]
    have hL : eval₂ φ (matPt g) (∑ u : Fin n, ∑ v : Fin n,
        C (b.val i u * b.inv v j) * X (false, u, v)) =
        ∑ u : Fin n, ∑ v : Fin n, φ (b.val i u) * g.inv u v * φ (b.inv v j) := by
      change eval₂Hom φ (matPt g) (∑ u : Fin n, ∑ v : Fin n,
        C (b.val i u * b.inv v j) * X (false, u, v)) = _
      simp only [map_sum, map_mul, MvPolynomial.coe_eval₂Hom, eval₂_C, eval₂_X, matPt,
        Bool.false_eq_true, ite_false]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hL, Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => rfl
  · change eval₂ φ (matPt g) (∑ u : Fin n, ∑ v : Fin n,
      C (b.val i u * b.inv v j) * X (true, u, v)) =
      ((ICv.mp φ b) * g * (ICv.mp φ b)⁻¹).val i j
    have hL : eval₂ φ (matPt g) (∑ u : Fin n, ∑ v : Fin n,
        C (b.val i u * b.inv v j) * X (true, u, v)) =
        ∑ u : Fin n, ∑ v : Fin n, φ (b.val i u) * g.val u v * φ (b.inv v j) := by
      change eval₂Hom φ (matPt g) (∑ u : Fin n, ∑ v : Fin n,
        C (b.val i u * b.inv v j) * X (true, u, v)) = _
      simp only [map_sum, map_mul, MvPolynomial.coe_eval₂Hom, eval₂_C, eval₂_X, matPt, ite_true]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hL, Finset.sum_comm]
    change _ = ((ICv.mp φ b).val * g.val * (ICv.mp φ b).inv) i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => rfl

/-- Descend `G` to `G₀` over `K₀ = AlgebraicClosure (ZMod p)`, extract a split reductive model
`(G₁, w₁, R₀)` over `K₀`, extend it to `(G₁E, w₁, R₀)` over `E`, and record the base-changed
vanishing ideals for `G`, `G₁E`, and `P = b₁ * G₁E * b₁⁻¹`. -/
theorem const_split_model
    {p n : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (V : ValuationSubring (AlgebraicClosure F))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (hn : 0 < n)
    (hG_eq : ∀ x, x ∈ G ↔ ∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0)
    (hG_int : ∀ f h, (∀ g ∈ G, eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, eval (matPt g) f = 0) ∨ (∀ g ∈ G, eval (matPt g) h = 0))
    (hG_red : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) :
    let K₀ := AlgebraicClosure (ZMod p)
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let inc := IAN.inc V
    ∃ (ι_B : K₀ →+* B) (G₀ : Subgroup (Matrix (Fin n) (Fin n) K₀)ˣ)
      (S_fin : Finset (MvPolynomial (Bool × Fin n × Fin n) K₀))
      (r : ℕ) (w₁ : Fin n → Fin r → ℤ) (R₀ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
      (b₁ : (Matrix (Fin n) (Fin n) K₀)ˣ)
      (G₁E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
      (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ),
      let ι_E := inc.comp ι_B
      let G₁ := G₀.map (MulAut.conj b₁⁻¹).toMonoidHom
      (∀ x, x ∈ G₀ ↔ ∀ f ∈ S, eval₂ (Int.castRingHom K₀) (matPt x) f = 0) ∧
      (∀ x, x ∈ G₀ ↔ ∀ f ∈ S_fin, eval (matPt x) f = 0) ∧
      (∀ x, x ∈ P ↔ ∀ f ∈ S, eval₂ (Int.castRingHom E) (matPt x) f = 0) ∧
      P = G₁E.map (MulAut.conj (ICv.mp ι_E b₁)).toMonoidHom ∧
      RootS.Data R₀ ∧
      SatakeData.model G₁ w₁ R₀ ∧
      SatakeData.model G₁E w₁ R₀ ∧
      (∀ x ∈ G₁, ICv.mp ι_E x ∈ G₁E) ∧
      vanIdeal G = Ideal.map (MvPolynomial.map ι_B) (vanIdeal G₀) ∧
      vanIdeal P = Ideal.map (MvPolynomial.map ι_E) (vanIdeal G₀) ∧
      vanIdeal P = Ideal.map (MvPolynomial.map inc) (vanIdeal G) ∧
      vanIdeal G₁E = Ideal.map (MvPolynomial.map ι_E) (vanIdeal G₁) := by
  classical
  intro K₀ B E inc
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom inc.injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  letI : Algebra (ZMod p) B := (ZMod.castHom (dvd_refl p) B).toAlgebra
  let ι_B : K₀ →+* B := (IsAlgClosed.lift : K₀ →ₐ[ZMod p] B).toRingHom
  let ι_E : K₀ →+* E := inc.comp ι_B
  obtain ⟨S_fin, _, _, hS_iff⟩ := finset_eqs_of_set K₀ S
  let G₀ : Subgroup (Matrix (Fin n) (Fin n) K₀)ˣ :=
    { carrier := {x | ∀ f ∈ S, eval₂ (Int.castRingHom K₀) (matPt x) f = 0}
      one_mem' := fun f hf => by
        have h1 : (1 : (Matrix (Fin n) (Fin n) B)ˣ) ∈ G := G.one_mem
        have := (hG_eq 1).mp h1 f hf
        have hpt : matPt (1 : (Matrix (Fin n) (Fin n) B)ˣ) =
            ι_B ∘ matPt (1 : (Matrix (Fin n) (Fin n) K₀)ˣ) := by
          funext ⟨bl, i, j⟩; cases bl <;> simp [matPt, Matrix.one_apply, apply_ite ι_B]
        rw [hpt] at this
        apply ι_B.injective
        rw [map_zero, ← this]
        have hcomp : ι_B.comp (Int.castRingHom K₀) = Int.castRingHom B := RingHom.ext_int _ _
        have hev := MvPolynomial.hom_eval₂ f (Int.castRingHom K₀) ι_B (matPt 1)
        rw [hcomp] at hev
        exact hev.trans (by rfl)
      mul_mem' := fun {x y} hx hy f hf => by
        have hcomp : ι_B.comp (Int.castRingHom K₀) = Int.castRingHom B := RingHom.ext_int _ _
        have htoB : ∀ z : (Matrix (Fin n) (Fin n) K₀)ˣ,
            (∀ q ∈ S, eval₂ (Int.castRingHom K₀) (matPt z) q = 0) → ICv.mp ι_B z ∈ G :=
          fun z hz => (hG_eq _).mpr fun q hq => by
            have := congrArg ι_B (hz q hq)
            rw [map_zero] at this
            have hpt : matPt (ICv.mp ι_B z) = fun i => ι_B (matPt z i) := by
              funext ⟨bl, i, j⟩; cases bl <;> rfl
            rw [hpt, ← hcomp, ← MvPolynomial.hom_eval₂, this]
        have hxyB : ICv.mp ι_B (x * y) ∈ G := by
          rw [show ICv.mp ι_B (x * y) = ICv.mp ι_B x * ICv.mp ι_B y from map_mul _ _ _]
          exact G.mul_mem (htoB x hx) (htoB y hy)
        have := (hG_eq _).mp hxyB f hf
        have hpt : matPt (ICv.mp ι_B (x * y)) = fun i => ι_B (matPt (x * y) i) := by
          funext ⟨bl, i, j⟩; cases bl <;> rfl
        rw [hpt, ← hcomp, ← MvPolynomial.hom_eval₂] at this
        exact ι_B.injective (by rwa [map_zero])
      inv_mem' := fun {x} hx f hf => by
        have hcomp : ι_B.comp (Int.castRingHom K₀) = Int.castRingHom B := RingHom.ext_int _ _
        have hxB : ICv.mp ι_B x ∈ G := (hG_eq _).mpr fun q hq => by
          have := congrArg ι_B (hx q hq)
          rw [map_zero] at this
          have hpt : matPt (ICv.mp ι_B x) = fun i => ι_B (matPt x i) := by
            funext ⟨bl, i, j⟩; cases bl <;> rfl
          rw [hpt, ← hcomp, ← MvPolynomial.hom_eval₂, this]
        have hinvB : ICv.mp ι_B x⁻¹ ∈ G := by
          rw [show ICv.mp ι_B x⁻¹ = (ICv.mp ι_B x)⁻¹ from map_inv _ _]
          exact G.inv_mem hxB
        have := (hG_eq _).mp hinvB f hf
        have hpt : matPt (ICv.mp ι_B x⁻¹) = fun i => ι_B (matPt x⁻¹ i) := by
          funext ⟨bl, i, j⟩; cases bl <;> rfl
        rw [hpt, ← hcomp, ← MvPolynomial.hom_eval₂] at this
        exact ι_B.injective (by rwa [map_zero]) }
  have hG₀_eq : ∀ x, x ∈ G₀ ↔ ∀ f ∈ S, eval₂ (Int.castRingHom K₀) (matPt x) f = 0 := fun _ => Iff.rfl
  have hG₀_fin : ∀ x, x ∈ G₀ ↔ ∀ f ∈ S_fin, eval (matPt x) f = 0 := fun x =>
    (hG₀_eq x).trans (by
      simpa only [eval₂_id] using hS_iff K₀ (RingHom.id K₀) (matPt x))
  obtain ⟨hirr₀, hred₀⟩ := irred_and_reductive_descend ι_B S S_fin hS_iff G₀ G hG₀_eq hG_eq hG_int hG_red
  have hcl₀ : ∀ g : (Matrix (Fin n) (Fin n) K₀)ˣ,
      (∀ f, SatakeData.vanish G₀ f → eval (SatakeData.coord g.val g.inv) f = 0) → g ∈ G₀ :=
    fun g hg => (hG₀_fin g).mpr fun f hf => hg f fun x hx => (hG₀_fin x).mp hx f hf
  obtain ⟨b₁, w₀, hw₀, hm₀⟩ := NPGroupRoute.MaxWeights.exists_maximal (SatakeData.group G₀)
  obtain ⟨r, w₁, R₀, hRD, hmod₁⟩ := TorBasis.ready p hcl₀ hirr₀ hred₀ b₁ hw₀ hm₀
  let G₁ := G₀.map (MulAut.conj b₁⁻¹).toMonoidHom
  let S₁ : Finset (MvPolynomial (Bool × Fin n × Fin n) K₀) := S_fin.image (conjPoly b₁)
  have hG₁_cut : ∀ g : (Matrix (Fin n) (Fin n) K₀)ˣ,
      g ∈ G₁ ↔ ∀ q ∈ S₁, eval₂ (RingHom.id K₀) (SatakeData.coord g.val g.inv) q = 0 := by
    intro g
    constructor
    · rintro ⟨x, hx, rfl⟩ q hq
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
      change eval₂ (RingHom.id K₀) (matPt (b₁⁻¹ * x * b₁)) (conjPoly b₁ f) = 0
      rw [eval₂_conjPoly]
      have : ICv.mp (RingHom.id K₀) b₁ = b₁ := Units.ext (by ext; simp [ICv.mp])
      rw [this, show b₁ * (b₁⁻¹ * x * b₁) * b₁⁻¹ = x by group, eval₂_id]
      exact (hG₀_fin x).mp hx f hf
    · intro hq
      refine ⟨b₁ * g * b₁⁻¹, (hG₀_fin _).mpr fun f hf => ?_, by
        change b₁⁻¹ * (b₁ * g * b₁⁻¹) * (b₁⁻¹)⁻¹ = g; group⟩
      have h := hq (conjPoly b₁ f) (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
      rw [show SatakeData.coord g.val g.inv = matPt g from rfl, eval₂_conjPoly] at h
      have : ICv.mp (RingHom.id K₀) b₁ = b₁ := Units.ext (by ext; simp [ICv.mp])
      rwa [this, eval₂_id] at h
  obtain ⟨G₁E, hmod₁E, hG₁E_cut⟩ :=
    Conjectures.LanglandsBridges.V4SplitModelScalarExtension r K₀ R₀ n w₁ G₁ S₁ hn hmod₁ hG₁_cut E ι_E
  let b₁E : (Matrix (Fin n) (Fin n) E)ˣ := ICv.mp ι_E b₁
  let P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ := G₁E.map (MulAut.conj b₁E).toMonoidHom
  have hP_fin : ∀ x, x ∈ P ↔ ∀ f ∈ S_fin, eval₂ ι_E (matPt x) f = 0 := by
    intro x; constructor
    · rintro ⟨y, hy, rfl⟩ f hf
      have h := (hG₁E_cut y).mp hy (conjPoly b₁ f) (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
      change eval₂ ι_E (matPt y) (conjPoly b₁ f) = 0 at h
      rwa [eval₂_conjPoly] at h
    · intro hx
      refine ⟨b₁E⁻¹ * x * b₁E, (hG₁E_cut _).mpr fun q hq => ?_, by
        change b₁E * (b₁E⁻¹ * x * b₁E) * b₁E⁻¹ = x; group⟩
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
      change eval₂ ι_E (matPt (b₁E⁻¹ * x * b₁E)) (conjPoly b₁ f) = 0
      rw [eval₂_conjPoly, show b₁E * (b₁E⁻¹ * x * b₁E) * b₁E⁻¹ = x by group]
      exact hx f hf
  have hP_eq : ∀ x, x ∈ P ↔ ∀ f ∈ S, eval₂ (Int.castRingHom E) (matPt x) f = 0 := fun x =>
    (hP_fin x).trans (hS_iff E ι_E (matPt x)).symm
  have hG_fin : ∀ x, x ∈ G ↔ ∀ f ∈ S_fin, eval₂ ι_B (matPt x) f = 0 := fun x =>
    (hG_eq x).trans (hS_iff B ι_B (matPt x))
  have hG₁E_map : ∀ x ∈ G₁, ICv.mp ι_E x ∈ G₁E := fun x hx =>
    (hG₁E_cut _).mpr fun q hq => by
      change eval₂ ι_E (matPt (ICv.mp ι_E x)) q = 0
      have hpt : matPt (ICv.mp ι_E x) = fun i => ι_E (matPt x i) := by
        funext ⟨bl, i, j⟩; cases bl <;> rfl
      rw [hpt]
      change eval₂ (ι_E.comp (RingHom.id K₀)) (fun i => ι_E (matPt x i)) q = 0
      rw [← MvPolynomial.hom_eval₂]
      have h0 := (hG₁_cut x).mp hx q hq
      change eval (matPt x) q = 0 at h0
      have : eval₂ (RingHom.id K₀) (matPt x) q = 0 := h0
      rw [this, map_zero]
  have hvanG : vanIdeal G = Ideal.map (MvPolynomial.map ι_B) (vanIdeal G₀) :=
    van_extend_of_algClosed ι_B S_fin G₀ G hG₀_fin hG_fin
  have hvanP : vanIdeal P = Ideal.map (MvPolynomial.map ι_E) (vanIdeal G₀) :=
    van_extend_of_algClosed ι_E S_fin G₀ P hG₀_fin hP_fin
  have hvanG₁E : vanIdeal G₁E = Ideal.map (MvPolynomial.map ι_E) (vanIdeal G₁) :=
    van_extend_of_algClosed ι_E S₁ G₁ G₁E (fun x => (hG₁_cut x).trans (by rfl)) hG₁E_cut
  have hvanPG : vanIdeal P = Ideal.map (MvPolynomial.map inc) (vanIdeal G) := by
    rw [hvanP, hvanG, Ideal.map_map]
    exact congrArg (fun φ : MvPolynomial (Bool × Fin n × Fin n) K₀ →+*
        MvPolynomial (Bool × Fin n × Fin n) E => Ideal.map φ (vanIdeal G₀))
      (RingHom.ext fun q => (MvPolynomial.map_map ι_B inc q).symm)
  exact ⟨ι_B, G₀, S_fin, r, w₁, R₀, b₁, G₁E, P, hG₀_eq, hG₀_fin, hP_eq, rfl, hRD, hmod₁, hmod₁E,
    hG₁E_map, hvanG, hvanP, hvanPG, hvanG₁E⟩

end
end V4UMPA

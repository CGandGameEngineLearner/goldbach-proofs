import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.TorusAction
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.RootSubgroups
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.HighestWeight
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Bruhat
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.ModelLines

/-!
Unimodularity of the adjoint representation of a reductive group `G`:
`∀ g ∈ G, det(Ad(g)) = 1` on `Lie(G)`, in all characteristics (including `p = 2, 3`).
-/

namespace V4LRU.AdDet
noncomputable section

open scoped BigOperators Classical
open V4LRU.RootData
open V4LRU.RootData

/-- First-order Taylor coefficient of an `MvPolynomial` along a line `c + X * v`. -/
lemma coeff1_eq_sum_pderiv {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (c v : ι → R) (f : MvPolynomial ι R) :
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (c i) + Polynomial.X * Polynomial.C (v i)) f).coeff 1 =
    ∑ i : ι, MvPolynomial.eval c (MvPolynomial.pderiv i f) * v i := by
  let φ : MvPolynomial ι R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (c i) + Polynomial.X * Polynomial.C (v i))
  have h0 : ∀ p : MvPolynomial ι R, (φ p).coeff 0 = MvPolynomial.eval c p := fun p => by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m a =>
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Finsupp.prod, Polynomial.eval_prod,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, zero_mul, add_zero,
        MvPolynomial.eval_monomial]
  change (φ f).coeff 1 = _
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [φ, MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j ih =>
    rw [map_mul, show φ (MvPolynomial.X j) = Polynomial.C (c j) + Polynomial.X * Polynomial.C (v j)
      from MvPolynomial.eval₂Hom_X' _ _ j]
    have hcoeff : (φ p * (Polynomial.C (c j) + Polynomial.X * Polynomial.C (v j))).coeff 1 =
        (φ p).coeff 1 * c j + (φ p).coeff 0 * v j := by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        show φ p * (Polynomial.X * Polynomial.C (v j)) = (φ p * Polynomial.C (v j)) * Polynomial.X
          by ring,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    rw [hcoeff, ih, h0 p]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h

/-- The Lie algebra `Lie(G) = T_1 G ⊆ M_n(B)` defined by the vanishing ideal of `G`. -/
def lieG {n : ℕ} {B : Type} [Field B] (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) :
    Submodule B (Matrix (Fin n) (Fin n) B) :=
  { carrier := {A | ∀ f : MvPolynomial (Bool × Fin n × Fin n) B,
      (∀ x ∈ G, MvPolynomial.eval (coord x.val x.inv) f = 0) →
      (MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
          Polynomial.X * Polynomial.C (coord A (-A) i)) f).coeff 1 = 0}
    zero_mem' := fun f _ => by
      rw [coeff1_eq_sum_pderiv]
      refine Finset.sum_eq_zero fun ⟨b, i, j⟩ _ => by cases b <;> simp [coord]
    , add_mem' := fun {A₁ A₂} h₁ h₂ f hf => by
      have e1 := h₁ f hf; have e2 := h₂ f hf
      rw [coeff1_eq_sum_pderiv] at e1 e2 ⊢
      have hsplit : ∀ i : Bool × Fin n × Fin n,
          coord (A₁ + A₂) (-(A₁ + A₂)) i = coord A₁ (-A₁) i + coord A₂ (-A₂) i := by
        rintro ⟨b, r, c⟩; cases b <;> simp [coord] <;> abel
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib, e1, e2, add_zero]
    smul_mem' := fun c {A} h f hf => by
      have e1 := h f hf
      rw [coeff1_eq_sum_pderiv] at e1 ⊢
      have hsc : ∀ i : Bool × Fin n × Fin n,
          coord (c • A) (-(c • A)) i = c * coord A (-A) i := by
        rintro ⟨b, r, c'⟩; cases b <;> simp [coord]
      simp_rw [hsc]
      have : ∑ i, MvPolynomial.eval (coord (1 : Matrix (Fin n) (Fin n) B) 1)
          (MvPolynomial.pderiv i f) * (c * coord A (-A) i) =
        c * ∑ i, MvPolynomial.eval (coord (1 : Matrix (Fin n) (Fin n) B) 1)
          (MvPolynomial.pderiv i f) * coord A (-A) i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, e1, mul_zero] }

/-- Conjugation by `g ∈ G` preserves `lieG G`. -/
lemma conj_mem_lieG {n : ℕ} {B : Type} [Field B]
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    {g : (Matrix (Fin n) (Fin n) B)ˣ} (hg : g ∈ G)
    {A : Matrix (Fin n) (Fin n) B} (hA : A ∈ lieG G) :
    g.val * A * g.inv ∈ lieG G := by
  intro f hf
  let A' := g.val * A * g.inv
  let substF : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin n × Fin n) B :=
    fun ⟨b, i, j⟩ =>
      ∑ k : Fin n, ∑ l : Fin n,
        MvPolynomial.C (g.val i k * g.inv l j) * MvPolynomial.X (b, k, l)
  let f' : MvPolynomial (Bool × Fin n × Fin n) B := MvPolynomial.eval₂ MvPolynomial.C substF f
  have hf' : ∀ x ∈ G, MvPolynomial.eval (coord x.val x.inv) f' = 0 := by
    intro x hx
    let φ₀ : MvPolynomial (Bool × Fin n × Fin n) B →+* B := MvPolynomial.eval (coord x.val x.inv)
    have hcomp : ∀ p : MvPolynomial (Bool × Fin n × Fin n) B,
        φ₀ (MvPolynomial.eval₂ MvPolynomial.C substF p) =
        MvPolynomial.eval₂ (RingHom.id B) (fun i => φ₀ (substF i)) p := fun p => by
      induction p using MvPolynomial.induction_on' with
      | add a b ha hb => simp only [MvPolynomial.eval₂_add, map_add, ha, hb]
      | monomial m c =>
        simp only [MvPolynomial.eval₂_monomial, map_mul, φ₀, MvPolynomial.eval_C,
          Finsupp.prod, map_prod, map_pow, RingHom.id_apply]
    have heq : MvPolynomial.eval (coord x.val x.inv) f' =
        MvPolynomial.eval (coord (g * x * g⁻¹).val (g * x * g⁻¹).inv) f := by
      change φ₀ (MvPolynomial.eval₂ MvPolynomial.C substF f) = _
      rw [hcomp f]
      refine congrArg (fun ψ => MvPolynomial.eval₂ (RingHom.id B) ψ f) (funext fun ⟨b, i, j⟩ => ?_)
      cases b <;>
        simp [substF, φ₀, coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm, Units.val_mul]
    rw [heq]
    exact hf (g * x * g⁻¹) (G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg))
  have hres := hA f' hf'
  let φ₁ : MvPolynomial (Bool × Fin n × Fin n) B →+* Polynomial B :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
        Polynomial.X * Polynomial.C (coord A (-A) i))
  have hcomp : ∀ p : MvPolynomial (Bool × Fin n × Fin n) B,
      φ₁ (MvPolynomial.eval₂ MvPolynomial.C substF p) =
      MvPolynomial.eval₂ Polynomial.C (fun i => φ₁ (substF i)) p := fun p => by
    induction p using MvPolynomial.induction_on' with
    | add a b ha hb => simp only [MvPolynomial.eval₂_add, map_add, ha, hb]
    | monomial m c =>
      simp only [MvPolynomial.eval₂_monomial, map_mul, φ₁,
        MvPolynomial.eval₂Hom_C, MvPolynomial.coe_eval₂Hom,
        Finsupp.prod, map_prod, map_pow]
  have heq_ev : MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
        Polynomial.X * Polynomial.C (coord A' (-A') i)) f =
      φ₁ (MvPolynomial.eval₂ MvPolynomial.C substF f) := by
    rw [hcomp f]
    refine congrArg (fun ψ => MvPolynomial.eval₂ Polynomial.C ψ f) (funext fun ⟨b, i, j⟩ => ?_)
    cases b
    · simp only [substF, map_sum, map_mul, φ₁, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Bool.false_eq_true, ite_false, coord, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [← map_mul, ← map_sum]; congr 1
        have := congrFun (congrFun g.val_inv i) j
        simpa [Matrix.mul_apply, Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm] using this.symm
      · have hterm : ∀ k l : Fin n,
            Polynomial.C (g.val i k) * Polynomial.C (g.inv l j) *
              (Polynomial.X * Polynomial.C ((-A) k l)) =
            Polynomial.X * Polynomial.C (-(g.val i k * A k l * g.inv l j)) := fun k l => by
          rw [Matrix.neg_apply, ← map_mul (Polynomial.C : B →+* Polynomial B)]
          rw [← mul_assoc, mul_comm (Polynomial.C _) Polynomial.X, mul_assoc, ← map_mul]
          congr 2; ring
        simp_rw [hterm, ← Finset.mul_sum, ← map_sum, Finset.sum_neg_distrib]
        congr 2; change -A' i j = _
        simp only [A', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc,
          ← Finset.sum_neg_distrib]
    · simp only [substF, map_sum, map_mul, φ₁, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        ite_true, coord, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [← map_mul, ← map_sum]; congr 1
        have := congrFun (congrFun g.val_inv i) j
        simpa [Matrix.mul_apply, Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm] using this.symm
      · have hterm : ∀ k l : Fin n,
            Polynomial.C (g.val i k) * Polynomial.C (g.inv l j) *
              (Polynomial.X * Polynomial.C (A k l)) =
            Polynomial.X * Polynomial.C (g.val i k * A k l * g.inv l j) := fun k l => by
          rw [← map_mul (Polynomial.C : B →+* Polynomial B)]
          rw [← mul_assoc, mul_comm (Polynomial.C _) Polynomial.X, mul_assoc, ← map_mul]
          congr 2; ring
        simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
        congr 2
        simp only [A', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [heq_ev]; exact hres

/-- The adjoint representation `Ad : G →* (lieG G ≃ₗ[B] lieG G)`. -/
def adEquiv {n : ℕ} {B : Type} [Field B] (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) :
    G →* (↥(lieG G) ≃ₗ[B] ↥(lieG G)) where
  toFun g := LinearEquiv.ofLinearMap
    { toFun := fun A => ⟨g.val.val * A.val * g.val.inv, conj_mem_lieG G g.property A.property⟩
      map_add' := fun A₁ A₂ => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c A => Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul]) }
    { toFun := fun A => ⟨g.val.inv * A.val * g.val.val, conj_mem_lieG G (G.inv_mem g.property) A.property⟩
      map_add' := fun A₁ A₂ => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c A => Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul]) }
    (LinearMap.ext fun A => Subtype.ext (by
      change g.val.val * (g.val.inv * A.val * g.val.val) * g.val.inv = A.val
      simp only [← mul_assoc, g.val.val_inv, Matrix.one_mul]
      rw [mul_assoc, g.val.val_inv, Matrix.mul_one]))
    (LinearMap.ext fun A => Subtype.ext (by
      change g.val.inv * (g.val.val * A.val * g.val.inv) * g.val.val = A.val
      simp only [← mul_assoc, g.val.inv_val, Matrix.one_mul]
      rw [mul_assoc, g.val.inv_val, Matrix.mul_one]))
  map_one' := LinearEquiv.ext fun A => Subtype.ext (by simp)
  map_mul' g₁ g₂ := LinearEquiv.ext fun A => Subtype.ext (by
    change (g₁.val.val * g₂.val.val) * A.val * (g₂.val.inv * g₁.val.inv) =
      g₁.val.val * (g₂.val.val * A.val * g₂.val.inv) * g₁.val.inv
    simp only [mul_assoc])

/-- A linear endomorphism of a finite-dimensional vector space admitting a finite
decreasing filtration `F : ℕ → Submodule B V` with `F 0 = ⊤`, `F m = ⊥`, and
`f x - x ∈ F (k + 1)` for all `x ∈ F k` has determinant `1`. -/
lemma det_eq_one_of_filtration {B : Type*} [Field B] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module B V] [FiniteDimensional B V]
      (f : V →ₗ[B] V) (F : ℕ → Submodule B V),
      F 0 = ⊤ → F m = ⊥ → (∀ k, F (k + 1) ≤ F k) →
      (∀ k, ∀ x ∈ F k, f x - x ∈ F (k + 1)) →
      LinearMap.det f = 1 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ f F h0 hm _ _
    have hbot : (⊤ : Submodule B V) = ⊥ := h0.symm.trans hm
    have : Subsingleton V := ⟨fun x y => by
      have hx : x ∈ (⊥ : Submodule B V) := hbot ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule B V) := hbot ▸ Submodule.mem_top
      rw [(Submodule.mem_bot B).mp hx, (Submodule.mem_bot B).mp hy]⟩
    exact LinearMap.det_eq_one_of_subsingleton f
  | succ m ih =>
    intro V _ _ _ f F h0 hm hdec hstep
    let W : Submodule B V := F 1
    have hW_inv : ∀ x ∈ W, f x ∈ W := fun x hx => by
      have hd := hstep 1 x hx
      have hd1 : f x - x ∈ W := hdec 1 hd
      simpa using W.add_mem hd1 hx
    let fW : ↥W →ₗ[B] ↥W := f.restrict hW_inv
    let FW : ℕ → Submodule B ↥W := fun k => (F (k + 1)).comap W.subtype
    have hdetW : LinearMap.det fW = 1 := ih fW FW
      (by ext ⟨x, hx⟩; exact ⟨fun _ => trivial, fun _ => hx⟩)
      (by ext ⟨x, hx⟩
          change x ∈ F (m + 1) ↔ (⟨x, hx⟩ : ↥W) ∈ (⊥ : Submodule B ↥W)
          rw [hm, Submodule.mem_bot, Submodule.mem_bot]
          exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
      (fun k x hx => hdec (k + 1) hx)
      (fun k x hx => hstep (k + 1) x.val hx)
    obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
    let bW := Module.Basis.ofVectorSpace B ↥W
    let bC := Module.Basis.ofVectorSpace B ↥C
    let e : (↥W × ↥C) ≃ₗ[B] V := Submodule.prodEquivOfIsCompl W C hWC
    let b := bW.prod bC |>.map e
    have hbr : ∀ p, b.repr (e p) = (bW.prod bC).repr p := fun p => by
      change (bW.prod bC).repr (e.symm (e p)) = _
      rw [LinearEquiv.symm_apply_apply]
    let ι := Module.Basis.ofVectorSpaceIndex B ↥W ⊕ Module.Basis.ofVectorSpaceIndex B ↥C
    have hmat : LinearMap.toMatrix b b f =
        Matrix.fromBlocks (LinearMap.toMatrix bW bW fW) (LinearMap.toMatrix bC bW
          { toFun := fun c => ⟨f c.val - c.val, by
              have hc0 : c.val ∈ F 0 := h0.symm ▸ Submodule.mem_top
              exact hstep 0 c.val hc0⟩
            map_add' := fun c₁ c₂ => Subtype.ext (by simp [map_add]; abel)
            map_smul' := fun a c => Subtype.ext (by simp [map_smul, smul_sub]) })
          0 1 := by
      ext (i | i) (j | j)
      · have hb1 : b (Sum.inl j) = (bW j).val := by simp [b, e]
        have heq : f (bW j).val = e (fW (bW j), 0) := by simp [e, fW]
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, hb1, heq, hbr]
        simp [Module.Basis.prod_repr_inl]
      · have hb2 : b (Sum.inr j) = (bC j).val := by simp [b, e]
        have hcW : f (bC j).val - (bC j).val ∈ W :=
          hstep 0 (bC j).val (h0.symm ▸ Submodule.mem_top)
        have heq : f (bC j).val = e (⟨f (bC j).val - (bC j).val, hcW⟩, bC j) := by
          simp [e, sub_add_cancel]
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, hb2, heq, hbr, Module.Basis.prod_repr_inl]
        rw [LinearMap.toMatrix_apply]; rfl
      · have hb1 : b (Sum.inl j) = (bW j).val := by simp [b, e]
        have heq : f (bW j).val = e (fW (bW j), 0) := by simp [e, fW]
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hb1, heq, hbr,
          Module.Basis.prod_repr_inr]; simp
      · have hb2 : b (Sum.inr j) = (bC j).val := by simp [b, e]
        have hcW : f (bC j).val - (bC j).val ∈ W :=
          hstep 0 (bC j).val (h0.symm ▸ Submodule.mem_top)
        have heq : f (bC j).val = e (⟨f (bC j).val - (bC j).val, hcW⟩, bC j) := by
          simp [e, sub_add_cancel]
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, hb2, heq, hbr, Module.Basis.prod_repr_inr]
        simp [Matrix.one_apply, bC.repr_self, Finsupp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix b f, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one, LinearMap.det_toMatrix bW fW, hdetW]

/-- `det(Ad(u)) = 1` for every strictly `e`-upper-unitriangular `u ∈ G`. -/
lemma ad_det_high {n : ℕ} {B : Type} [Field B]
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (e : Fin n → ℤ)
    {u : (Matrix (Fin n) (Fin n) B)ˣ} (hu : u ∈ G)
    (hh : ∀ i j : Fin n, e i ≤ e j → (u.val - 1) i j = 0) :
    LinearMap.det (adEquiv G ⟨u, hu⟩).toLinearMap = 1 := by
  let M₀ : ℤ := (Finset.univ.sup fun i : Fin n => (e i).natAbs : ℕ)
  have he_bd : ∀ i : Fin n, -M₀ ≤ e i ∧ e i ≤ M₀ := fun i => by
    have h1 : (e i).natAbs ≤ (Finset.univ.sup fun j : Fin n => (e j).natAbs) :=
      Finset.le_sup (f := fun j : Fin n => (e j).natAbs) (Finset.mem_univ i)
    dsimp [M₀]; omega
  let M : ℤ := 2 * M₀
  have hbound : ∀ i j : Fin n, -M ≤ e i - e j ∧ e i - e j ≤ M := fun i j => by
    have := he_bd i; have := he_bd j; dsimp [M]; omega
  have hhi_inv : ∀ i j : Fin n, e i ≤ e j → (u.inv - 1) i j = 0 := by
    have hh' : ∀ i j : Fin n, e i < e j → u.val i j = 0 := fun i j hij => by
      have := hh i j hij.le
      rw [Matrix.sub_apply, Matrix.one_apply_ne (fun h => by subst h; omega), sub_zero] at this
      exact this
    have hdiag : ∀ i j : Fin n, e i = e j → u.val i j = (1 : Matrix (Fin n) (Fin n) B) i j :=
      fun i j hij => sub_eq_zero.mp (hh i j hij.le)
    have hinv_up : ∀ i j : Fin n, e i < e j → u.inv i j = 0 := by
      have haux : ∀ (d : ℕ) (i j : Fin n), e i < e j → (e i - (-M₀)).toNat ≤ d → u.inv i j = 0 := by
        intro d; induction d with
        | zero =>
          intro i j hij hd
          have hprod := congrFun (congrFun u.val_inv i) j
          rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h => by subst h; omega)] at hprod
          have hsum : ∑ k : Fin n, u.val i k * u.inv k j = u.inv i j := by
            rw [Finset.sum_eq_single i]
            · rw [hdiag i i rfl, Matrix.one_apply_eq, one_mul]
            · intro k _ hki
              by_cases h1 : e i < e k
              · rw [hh' i k h1, zero_mul]
              · by_cases h2 : e k = e i
                · rw [hdiag i k h2.symm, Matrix.one_apply_ne hki.symm, zero_mul]
                · have := (he_bd k).1; have := (he_bd i).1; omega
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsum] at hprod; exact hprod
        | succ d ih =>
          intro i j hij hd
          have hprod := congrFun (congrFun u.val_inv i) j
          rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h => by subst h; omega)] at hprod
          have hsum : ∑ k : Fin n, u.val i k * u.inv k j = u.inv i j := by
            rw [Finset.sum_eq_single i]
            · rw [hdiag i i rfl, Matrix.one_apply_eq, one_mul]
            · intro k _ hki
              by_cases h1 : e i < e k
              · rw [hh' i k h1, zero_mul]
              · by_cases h2 : e k = e i
                · rw [hdiag i k h2.symm, Matrix.one_apply_ne hki.symm, zero_mul]
                · have := (he_bd k).1; have := (he_bd i).1
                  rw [ih k j (by omega) (by omega), mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsum] at hprod; exact hprod
      intro i j hij; exact haux (e i - (-M₀)).toNat i j hij le_rfl
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · rw [Matrix.sub_apply, hinv_up i j hlt,
        Matrix.one_apply_ne (fun h => by subst h; omega), sub_zero]
    · have hprod := congrFun (congrFun u.val_inv i) j
      rw [Matrix.mul_apply] at hprod
      have hsum : ∑ k : Fin n, u.val i k * u.inv k j = u.inv i j := by
        rw [Finset.sum_eq_single i]
        · rw [hdiag i i rfl, Matrix.one_apply_eq, one_mul]
        · intro k _ hki
          by_cases h1 : e i < e k
          · rw [hh' i k h1, zero_mul]
          · by_cases h2 : e k = e i
            · rw [hdiag i k h2.symm, Matrix.one_apply_ne hki.symm, zero_mul]
            · rw [hinv_up k j (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at hprod
      rw [Matrix.sub_apply, hprod, sub_self]
  let F : ℕ → Submodule B ↥(lieG G) := fun k =>
    { carrier := {A | ∀ i j : Fin n, e i - e j < -M + (k : ℤ) → A.val i j = 0}
      zero_mem' := fun _ _ _ => rfl, add_mem' := fun {a b} ha hb i j hij => by
        change (a.val + b.val) i j = 0
        rw [Matrix.add_apply, ha i j hij, hb i j hij, add_zero]
      smul_mem' := fun c a ha i j hij => by
        change (c • a.val) i j = 0
        rw [Matrix.smul_apply, ha i j hij, smul_zero] }
  apply det_eq_one_of_filtration (2 * M.toNat + 1) (adEquiv G ⟨u, hu⟩).toLinearMap F
  · ext A; exact ⟨fun _ => trivial, fun _ i j hij => absurd hij (by have := (hbound i j).1; omega)⟩
  · ext A; change (∀ i j, e i - e j < -M + (2 * M.toNat + 1 : ℕ) → A.val i j = 0) ↔ A = 0
    exact ⟨fun h => Subtype.ext (Matrix.ext fun i j => h i j (by
        have := (hbound i j).2; omega)),
      fun h i j _ => by subst h; rfl⟩
  · intro k A hA i j hij; exact hA i j (by omega)
  · intro k A hA i j hij
    let N := u.val - 1
    let N' := u.inv - 1
    have hdiff : u.val * A.val * u.inv - A.val = N * A.val + A.val * N' + N * A.val * N' := by
      simp only [N, N', sub_mul, mul_sub, one_mul, mul_one]; abel
    change (u.val * A.val * u.inv - A.val) i j = 0
    rw [hdiff, Matrix.add_apply, Matrix.add_apply]
    have h1 : (N * A.val) i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hil : e i ≤ e l
      · simp [N, hh i l hil]
      · simp [hA l j (by omega)]
    have h2 : (A.val * N') i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlj : e l ≤ e j
      · rw [show N' l j = 0 from hhi_inv l j hlj, mul_zero]
      · simp [hA i l (by omega)]
    have h3 : (N * A.val * N') i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlj : e l ≤ e j
      · rw [show N' l j = 0 from hhi_inv l j hlj, mul_zero]
      · have hNA : (N * A.val) i l = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hiq : e i ≤ e q
          · simp [N, hh i q hiq]
          · simp [hA q l (by omega)]
        simp [hNA]
    simp [h1, h2, h3]

/-- Weight-space decomposition of `lieG G` and `det(Ad(T(t))) = 1` for all `t : Fin r → Bˣ`. -/
lemma ad_det_torus {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hmd : Model B G w D)
    (horth_zero : ∀ x : Fin r → ℤ,
      x ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
      (∀ d ∈ D, pair x d.2 = 0) → x = 0)
    (hpair2 : ∀ d ∈ D, pair d.1 d.2 = 2)
    (hrefl_D : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D)
    (t : Fin r → Bˣ) (gt : (Matrix (Fin n) (Fin n) B)ˣ) (hgt : gt ∈ G)
    (hgt_val : gt.val = Tmat w t) :
    LinearMap.det (adEquiv G ⟨gt, hgt⟩).toLinearMap = 1 := by
  let Wdiff : Finset (Fin r → ℤ) :=
    Finset.univ.image fun p : Fin n × Fin n => w p.1 - w p.2
  let ws : (Fin r → ℤ) → Submodule B ↥(lieG G) := fun a =>
    { carrier := {A | ∀ i j : Fin n, A.val i j ≠ 0 → w i - w j = a}
      zero_mem' := fun _ _ h => absurd rfl h, add_mem' := fun {a b} ha hb i j h => by
        change (a.val + b.val) i j ≠ 0 at h; rw [Matrix.add_apply] at h
        by_cases h1 : a.val i j = 0
        · rw [h1, zero_add] at h; exact hb i j h
        · exact ha i j h1
      smul_mem' := fun c _ ha i j h => by
        change c * _ ≠ 0 at h; exact ha i j (right_ne_zero_of_mul h) }
  -- Show any finite-set projection onto weight a preserves lieG G!
  have hproj_mem : ∀ (a : Fin r → ℤ) (A : ↥(lieG G)),
      (Matrix.of fun i j => if w i - w j = a then A.val i j else 0) ∈ lieG G := by
    intro a A
    let S_other := Wdiff.erase a
    -- Build a polynomial operator P in Ad(T(s)) equal to 1 on weight a and 0 on S_other
    have hex_op : ∀ s : Finset (Fin r → ℤ), a ∉ s →
        ∃ (L : ↥(lieG G) →ₗ[B] ↥(lieG G)),
          ∀ X : ↥(lieG G), ∀ i j : Fin n,
            (L X).val i j = if w i - w j = a then X.val i j
              else if w i - w j ∈ s then 0 else (L X).val i j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _; exact ⟨LinearMap.id, fun X i j => by by_cases h1 : w i - w j = a <;> simp [h1]⟩
      | @insert b s hb ih =>
        intro ha
        have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self b s)
        have ha' : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
        obtain ⟨L₁, hL₁⟩ := ih ha'
        have hex_t : ∃ s₀ : Fin r → Bˣ, ev s₀ a ≠ ev s₀ b := by
          by_contra hall; push Not at hall
          exact hab (ev_eq_imp_eq (B := B) hall)
        obtain ⟨s₀, hs₀⟩ := hex_t
        obtain ⟨gs, hgsG, hgs_val⟩ := hmd.2.2.2.2.1 s₀
        let c : B := ((ev s₀ a : B) - (ev s₀ b : B))⁻¹
        have hc_ne : (ev s₀ a : B) - (ev s₀ b : B) ≠ 0 :=
          sub_ne_zero.mpr fun h => hs₀ (Units.ext h)
        let L₂ : ↥(lieG G) →ₗ[B] ↥(lieG G) :=
          c • ((adEquiv G ⟨gs, hgsG⟩).toLinearMap - (ev s₀ b : B) • LinearMap.id)
        refine ⟨L₂.comp L₁, fun X i j => ?_⟩
        have hL₂_ent : ∀ Y : ↥(lieG G), (L₂ Y).val i j =
            c * ((ev s₀ (w i - w j) : B) - (ev s₀ b : B)) * Y.val i j := fun Y => by
          change c * ((gs.val * Y.val * gs.inv) i j - (ev s₀ b : B) * Y.val i j) = _
          rw [conj_Tmat_apply w s₀ gs hgs_val]; ring
        rw [LinearMap.comp_apply, hL₂_ent]
        by_cases hw1 : w i - w j = a
        · rw [if_pos hw1, hL₁ X i j, if_pos hw1, hw1]
          simp only [c, inv_mul_cancel₀ hc_ne, one_mul]
        · rw [if_neg hw1]
          by_cases hw2 : w i - w j = b
          · simp [hw2]
          · by_cases hw3 : w i - w j ∈ s
            · simp [hw3, hL₁ X i j, hw1]
            · simp [hw2, hw3]
    obtain ⟨L, hL⟩ := hex_op S_other (Finset.notMem_erase a Wdiff)
    have heq : (L A).val = Matrix.of fun i j => if w i - w j = a then A.val i j else 0 := by
      ext i j; have := hL A i j
      by_cases hw1 : w i - w j = a
      · simpa [hw1] using this
      · have hmem : w i - w j ∈ S_other := Finset.mem_erase.mpr
          ⟨hw1, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ (i, j), rfl⟩⟩
        simpa [hw1, hmem] using this
    exact heq ▸ (L A).property
  -- Every A ∈ lieG G is the sum of its weight components, which are linearly independent
  let comp : (Fin r → ℤ) → ↥(lieG G) → ↥(lieG G) := fun a A =>
    ⟨Matrix.of fun i j => if w i - w j = a then A.val i j else 0, hproj_mem a A⟩
  have hsum_comp : ∀ A : ↥(lieG G), A = ∑ a ∈ Wdiff, comp a A := fun A =>
    Subtype.ext (Matrix.ext fun i j => by
      have h1 : (∑ a ∈ Wdiff, comp a A).val i j = ∑ a ∈ Wdiff, (comp a A).val i j := by
        rw [Submodule.coe_sum, Matrix.sum_apply]
      rw [h1, Finset.sum_eq_single (w i - w j)]
      · simp [comp]
      · intro a _ ha; simp [comp, ha.symm]
      · intro h; exact absurd (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ (i, j), rfl⟩) h)
  -- Pick a basis b_a of each weight space ws a, union gives a basis of lieG G
  let bW := fun a : ↥Wdiff => Module.Basis.ofVectorSpace B ↥(ws a.val)
  let ι := Σ a : ↥Wdiff, Module.Basis.ofVectorSpaceIndex B ↥(ws a.val)
  let v : ι → ↥(lieG G) := fun p => (bW p.1 p.2).val
  have hv_li : LinearIndependent B v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨a, idx⟩
    have hcomp_eq : ∀ p : ι, comp a.val (v p) = if p.1 = a then v p else 0 := fun p => by
      by_cases hp : p.1 = a
      · subst hp; rw [if_pos rfl]; apply Subtype.ext; ext i j
        by_cases hw : w i - w j = p.1.val
        · simp [comp, hw]
        · simp only [comp, Matrix.of_apply, if_neg hw]
          by_contra hne; exact hw ((bW p.1 p.2).property i j (Ne.symm hne))
      · rw [if_neg hp]; apply Subtype.ext; ext i j
        by_cases hw : w i - w j = a.val
        · simp only [comp, Matrix.of_apply, if_pos hw, Submodule.coe_zero, Matrix.zero_apply]
          by_contra hne; apply hp; apply Subtype.ext
          exact ((bW p.1 p.2).property i j hne).symm.trans hw
        · simp [comp, hw]
    have hca : ∑ j, c ⟨a, j⟩ • (bW a j).val = 0 := by
      have h0 : comp a.val (∑ p : ι, c p • v p) = 0 := by rw [hc]; apply Subtype.ext; ext i j; simp [comp]
      have hlin : comp a.val (∑ p : ι, c p • v p) = ∑ p : ι, c p • comp a.val (v p) := by
        apply Subtype.ext; ext i j
        simp only [comp, Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hlin] at h0
      simp_rw [hcomp_eq, smul_ite, smul_zero] at h0
      rw [Fintype.sum_sigma] at h0
      rw [Finset.sum_eq_single a] at h0
      · simpa [v] using h0
      · intro a' _ ha'; simp [ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    have hca' : ∑ j, c ⟨a, j⟩ • bW a j = 0 := Subtype.ext (by
      have h1 : (∑ j, c ⟨a, j⟩ • bW a j).val = ∑ j, c ⟨a, j⟩ • (bW a j).val := by
        rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun j _ => rfl
      rw [h1, hca]; rfl)
    exact Fintype.linearIndependent_iff.mp (bW a).linearIndependent (fun j => c ⟨a, j⟩) hca' idx
  have hv_span : ⊤ ≤ Submodule.span B (Set.range v) := fun A _ => by
    rw [hsum_comp A]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hmem : comp a A ∈ ws a := fun i j hij => by
      simp only [comp, Matrix.of_apply] at hij
      by_cases h : w i - w j = a
      · exact h
      · simp [h] at hij
    have hsp := (bW ⟨a, ha⟩).mem_span ⟨comp a A, hmem⟩
    have hle : Submodule.map (ws a).subtype (Submodule.span B (Set.range (bW ⟨a, ha⟩))) ≤
        Submodule.span B (Set.range v) := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨⟨⟨a, ha⟩, j⟩, rfl⟩)
    exact hle ⟨⟨comp a A, hmem⟩, hsp, rfl⟩
  let b : Module.Basis ι B ↥(lieG G) := Module.Basis.mk hv_li hv_span
  have hdiag : ∀ (s : Fin r → Bˣ) (gs : (Matrix (Fin n) (Fin n) B)ˣ) (hgs : gs ∈ G),
      gs.val = Tmat w s →
      LinearMap.det (adEquiv G ⟨gs, hgs⟩).toLinearMap =
        (ev s (∑ a ∈ Wdiff, (Module.finrank B ↥(ws a) : ℤ) • a)).val := by
    intro s gs hgs hgs_v
    rw [← LinearMap.det_toMatrix b]
    have hact : ∀ p q : ι, (LinearMap.toMatrix b b (adEquiv G ⟨gs, hgs⟩).toLinearMap) p q =
        (Matrix.diagonal fun p : ι => (ev s p.1.val).val) p q := by
      intro p q
      have hact' : (adEquiv G ⟨gs, hgs⟩).toLinearMap (b q) = (ev s q.1.val).val • b q := by
        apply Subtype.ext; ext i j
        change (gs.val * (b q).val * gs.inv) i j = (ev s q.1.val).val * (b q).val i j
        rw [conj_Tmat_apply w s gs hgs_v]
        by_cases h0 : (b q).val i j = 0
        · simp [h0]
        · have hwt : w i - w j = q.1.val := (bW q.1 q.2).property i j (by simpa [b, v] using h0)
          rw [hwt]
      rw [LinearMap.toMatrix_apply, hact', map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q <;> simp [hpq, eq_comm]
    have hmat : LinearMap.toMatrix b b (adEquiv G ⟨gs, hgs⟩).toLinearMap =
        Matrix.diagonal fun p : ι => (ev s p.1.val).val := Matrix.ext hact
    rw [hmat, Matrix.det_diagonal, Fintype.prod_sigma]
    have hprod_a : ∀ a : ↥Wdiff,
        ∏ _j : Module.Basis.ofVectorSpaceIndex B ↥(ws a.val), (ev s a.val).val =
        ((ev s a.val) ^ (Module.finrank B ↥(ws a.val) : ℤ)).val := fun a => by
      rw [Finset.prod_const, Finset.card_univ, ← Units.val_pow_eq_pow_val, zpow_natCast]
      congr 2
      exact (Module.finrank_eq_card_basis (bW a)).symm
    simp_rw [hprod_a]
    have hval_prod : ∀ {α : Type} (S0 : Finset α) (f : α → Bˣ),
        ∏ x ∈ S0, (f x).val = (∏ x ∈ S0, f x).val := fun S0 f => by
      induction S0 using Finset.induction_on with
      | empty => simp
      | insert x S0 hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, ih, Units.val_mul]
    rw [hval_prod]
    congr 1
    have : ∏ a : ↥Wdiff, ev s a.val ^ (Module.finrank B ↥(ws a.val) : ℤ) =
        ∏ a ∈ Wdiff, ev s a ^ (Module.finrank B ↥(ws a) : ℤ) :=
      Finset.prod_coe_sort Wdiff (fun a => ev s a ^ (Module.finrank B ↥(ws a) : ℤ))
    rw [this]
    have hprod_zpow : ∀ {α : Type} (S0 : Finset α) (f : α → Bˣ) (q : ℤ),
        (∏ x ∈ S0, f x) ^ q = ∏ x ∈ S0, f x ^ q := fun S0 f q => by
      induction S0 using Finset.induction_on with
      | empty => simp
      | insert x S0 hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]
    have hzpow_sum : ∀ {α : Type} (S0 : Finset α) (u : Bˣ) (f : α → ℤ),
        u ^ (∑ x ∈ S0, f x) = ∏ x ∈ S0, u ^ f x := fun S0 u f => by
      induction S0 using Finset.induction_on with
      | empty => simp
      | insert x S0 hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]
    unfold ev
    calc ∏ a ∈ Wdiff, (∏ k : Fin r, s k ^ a k) ^ (Module.finrank B ↥(ws a) : ℤ)
        = ∏ a ∈ Wdiff, ∏ k : Fin r, s k ^ ((Module.finrank B ↥(ws a) : ℤ) * a k) :=
          Finset.prod_congr rfl fun a _ => by
            rw [hprod_zpow]; exact Finset.prod_congr rfl fun k _ => by rw [← zpow_mul, mul_comm]
      _ = ∏ k : Fin r, ∏ a ∈ Wdiff, s k ^ ((Module.finrank B ↥(ws a) : ℤ) * a k) := Finset.prod_comm
      _ = ∏ k : Fin r, s k ^ (∑ a ∈ Wdiff, (Module.finrank B ↥(ws a) : ℤ) * a k) :=
          Finset.prod_congr rfl fun k _ => (hzpow_sum _ _ _).symm
      _ = ∏ k : Fin r, s k ^ (∑ a ∈ Wdiff, (Module.finrank B ↥(ws a) : ℤ) • a) k :=
          Finset.prod_congr rfl fun k _ => by simp [Finset.sum_apply, smul_eq_mul]
  let lam : Fin r → ℤ := ∑ a ∈ Wdiff, (Module.finrank B ↥(ws a) : ℤ) • a
  have hlam_span : lam ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) := by
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hdim : Module.finrank B ↥(ws a) = 0
      · simp [hdim]
      · have hne : ws a ≠ ⊥ := fun hb => hdim (by rw [hb]; exact finrank_bot B _)
        obtain ⟨A, hA, hAnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hpin : Orbit4.pinning G w a A.val :=
          ⟨fun h0 => hAnz (Subtype.ext h0), hA, fun f hf => A.property f hf⟩
        let T := V4LRU.Roots.mkTorusChart w D G hmd
        have hT_eq : ∀ s, (T.t s).val = PinBundle.tor w s := fun _ => rfl
        have hgeom := PinLines.geom hmd
        have hpos : ResearchSupport.Defs.Ramanujan.C3.Positive T G a := by
          obtain ⟨u, hu, _, _⟩ := PinLines.pinned_ray (T := T) hmd hT_eq ha0 hpin
          exact ⟨fun x => (u x).val, hu⟩
        obtain ⟨c, hc⟩ := (FL.reflection_exists hgeom T).coroot a hpos
        have hmemD : (a, c) ∈ D := by
          apply (hmd.2.2.2.2.2.2 a c).mpr
          refine ⟨⟨ha0, A.val, hpin⟩, hc.1, ?_⟩
          obtain ⟨g, hgG, hgc⟩ := hc.2
          refine ⟨g, hgG, fun s => ?_⟩
          have h1 := congrArg Units.val (hgc s)
          have hinv_eq : (g⁻¹).val = g.inv := rfl
          rw [Units.val_mul, Units.val_mul, hinv_eq, hT_eq] at h1
          have h2 : PinBundle.tor w (fun i => s i / ev s a ^ c i) =
              PinBundle.tor w (s * ResearchSupport.Defs.Ramanujan.C3.coEval c
                (ResearchSupport.Defs.Ramanujan.C3.wtEval a s)⁻¹) := by
            unfold PinBundle.tor ResearchSupport.Defs.Ramanujan.C3.coEval
              ResearchSupport.Defs.Ramanujan.C3.wtEval ev
            congr 1; funext i; congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            change (s k / (∏ j, s j ^ a j) ^ c k) ^ w i k = (s k * ((∏ j, s j ^ a j)⁻¹ ^ c k)) ^ w i k
            rw [div_eq_mul_inv, inv_zpow]
          exact h1.trans h2.symm
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, c), hmemD, rfl⟩)))
  have hlam_orth : ∀ d ∈ D, pair lam d.2 = 0 := by
    intro d hd
    obtain ⟨_, _, sd, hsdG, hsd_conj⟩ := (hmd.2.2.2.2.2.2 d.1 d.2).mp hd
    have hdet_eq : ∀ s : Fin r → Bˣ, ev s lam = ev s (lam - pair lam d.2 • d.1) := by
      intro s
      let s' : Fin r → Bˣ := fun k => s k / ev s d.1 ^ d.2 k
      obtain ⟨gs', hgs'G, hgs'_val⟩ := hmd.2.2.2.2.1 s'
      obtain ⟨gs, hgsG, hgs_val⟩ := hmd.2.2.2.2.1 s
      have hconj_u : sd * gs * sd⁻¹ = gs' := Units.ext (by
        have hinv : sd.inv = (sd⁻¹).val := rfl
        rw [Units.val_mul, Units.val_mul, hgs_val, hgs'_val, ← hinv]; exact hsd_conj s)
      have h1 : LinearMap.det (adEquiv G ⟨gs', hgs'G⟩).toLinearMap =
          LinearMap.det (adEquiv G ⟨gs, hgsG⟩).toLinearMap := by
        have : (⟨gs', hgs'G⟩ : G) = ⟨sd, hsdG⟩ * ⟨gs, hgsG⟩ * ⟨sd, hsdG⟩⁻¹ :=
          Subtype.ext hconj_u.symm
        rw [this, map_mul, map_mul, map_inv]
        change LinearMap.det ((adEquiv G ⟨sd, hsdG⟩).toLinearMap.comp
          ((adEquiv G ⟨gs, hgsG⟩).toLinearMap.comp (adEquiv G ⟨sd, hsdG⟩)⁻¹.toLinearMap)) = _
        rw [LinearMap.det_comp, LinearMap.det_comp]
        have hinv_det : LinearMap.det (adEquiv G ⟨sd, hsdG⟩).toLinearMap *
            LinearMap.det (adEquiv G ⟨sd, hsdG⟩)⁻¹.toLinearMap = 1 := by
          rw [← LinearMap.det_comp, show (adEquiv G ⟨sd, hsdG⟩).toLinearMap.comp
            (adEquiv G ⟨sd, hsdG⟩)⁻¹.toLinearMap = LinearMap.id by
              ext x; simp, LinearMap.det_id]
        calc LinearMap.det (adEquiv G ⟨sd, hsdG⟩).toLinearMap *
              (LinearMap.det (adEquiv G ⟨gs, hgsG⟩).toLinearMap *
                LinearMap.det (adEquiv G ⟨sd, hsdG⟩)⁻¹.toLinearMap)
            = LinearMap.det (adEquiv G ⟨gs, hgsG⟩).toLinearMap *
              (LinearMap.det (adEquiv G ⟨sd, hsdG⟩).toLinearMap *
                LinearMap.det (adEquiv G ⟨sd, hsdG⟩)⁻¹.toLinearMap) := by ring
          _ = _ := by rw [hinv_det, mul_one]
      rw [hdiag s' gs' hgs'G hgs'_val, hdiag s gs hgsG hgs_val] at h1
      have hu1 : ev s' lam = ev s lam := Units.ext h1
      have hrefl : ev s' lam = ev s (lam - pair lam d.2 • d.1) := by
        rw [ev_sub]; unfold ev s'
        have hpow : (∏ k, s k ^ (pair lam d.2 • d.1) k) =
            (∏ k, s k ^ d.1 k) ^ pair lam d.2 := by
          have hp : ∀ {α : Type} (S0 : Finset α) (f : α → Bˣ) (q : ℤ),
              (∏ x ∈ S0, f x) ^ q = ∏ x ∈ S0, f x ^ q := fun S0 f q => by
            induction S0 using Finset.induction_on with
            | empty => simp
            | insert x S0 hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]
          rw [hp]; exact Finset.prod_congr rfl fun k _ => by
            rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]
        rw [hpow]
        have hdiv : ∏ k, (s k / ev s d.1 ^ d.2 k) ^ lam k =
            (∏ k, s k ^ lam k) / ∏ k, (ev s d.1 ^ d.2 k) ^ lam k := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun k _ => div_zpow _ _ _
        rw [hdiv]
        have hzs : ∀ {α : Type} (S0 : Finset α) (u : Bˣ) (f : α → ℤ),
            u ^ (∑ x ∈ S0, f x) = ∏ x ∈ S0, u ^ f x := fun S0 u f => by
          induction S0 using Finset.induction_on with
          | empty => simp
          | insert x S0 hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]
        congr 1
        calc ∏ k, (ev s d.1 ^ d.2 k) ^ lam k
            = ∏ k, (∏ j, s j ^ d.1 j) ^ (d.2 k * lam k) :=
              Finset.prod_congr rfl fun k _ => by rw [← zpow_mul]; rfl
          _ = (∏ j, s j ^ d.1 j) ^ (∑ k, d.2 k * lam k) := (hzs _ _ _).symm
          _ = (∏ j, s j ^ d.1 j) ^ pair lam d.2 := by
              congr 1; unfold pair; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      exact hu1.symm.trans hrefl
    have heq := ev_eq_imp_eq (B := B) hdet_eq
    have hsm : pair lam d.2 • d.1 = 0 := by
      have : lam - (lam - pair lam d.2 • d.1) = 0 := by rw [← heq, sub_self]
      simpa using this
    obtain ⟨l, hl⟩ := Function.ne_iff.mp ((hmd.2.2.2.2.2.2 d.1 d.2).mp hd).1.1
    have := congrFun hsm l
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_right hl
  have hlam0 : lam = 0 := horth_zero lam hlam_span hlam_orth
  rw [hdiag t gt hgt hgt_val, show ∑ a ∈ Wdiff, (Module.finrank B ↥(ws a) : ℤ) • a = lam from rfl,
    hlam0]
  simp [ev]

/-- Clear inverse matrix variables using the adjugate matrix polynomial. -/
private def clearDetPoly {n : ℕ} {B : Type} [CommRing B]
    (f : MvPolynomial (Bool × Fin n × Fin n) B) : MvPolynomial (Fin n × Fin n) B :=
  let detP : MvPolynomial (Fin n × Fin n) B :=
    (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det
  let adjP : Fin n → Fin n → MvPolynomial (Fin n × Fin n) B := fun i j =>
    (Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)).adjugate i j
  ∑ s ∈ f.support,
    MvPolynomial.C (f.coeff s) *
    detP ^ (f.totalDegree - ∑ z ∈ s.support, if z.1 then 0 else s z) *
    ∏ z ∈ s.support, (if z.1 then MvPolynomial.X z.2 else adjP z.2.1 z.2.2) ^ s z

private lemma eval_clearDetPoly {n : ℕ} {B : Type} [Field B]
    (f : MvPolynomial (Bool × Fin n × Fin n) B) (u : (Matrix (Fin n) (Fin n) B)ˣ) :
    MvPolynomial.eval (fun p : Fin n × Fin n => u.val p.1 p.2) (clearDetPoly f) =
    u.val.det ^ f.totalDegree * MvPolynomial.eval (coord u.val u.inv) f := by
  let evM : MvPolynomial (Fin n × Fin n) B →+* B :=
    MvPolynomial.eval fun p : Fin n × Fin n => u.val p.1 p.2
  have hdet_ev : evM (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det = u.val.det := by
    rw [RingHom.map_det evM]; congr 1; ext i j; simp [evM]
  have hadj_ev : ∀ i j : Fin n,
      evM ((Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)).adjugate i j) =
      u.val.det * u.inv i j := fun i j => by
    have hm : evM.mapMatrix (Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)).adjugate =
        u.val.adjugate := by
      rw [RingHom.map_adjugate]; congr 1; ext a b; simp [evM]
    have h1 := congrFun (congrFun hm i) j
    change evM _ = u.val.adjugate i j at h1
    rw [h1]
    have h2 : u.val.adjugate = u.val.det • u.inv := by
      have hu : u.val.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit)
      have := Matrix.mul_adjugate u.val
      calc u.val.adjugate = (u.inv * u.val) * u.val.adjugate := by rw [u.inv_val, Matrix.one_mul]
        _ = u.inv * (u.val * u.val.adjugate) := Matrix.mul_assoc _ _ _
        _ = u.inv * (u.val.det • 1) := by rw [this]
        _ = u.val.det • u.inv := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [h2, Matrix.smul_apply, smul_eq_mul]
  change evM (clearDetPoly f) = u.val.det ^ f.totalDegree * MvPolynomial.eval (coord u.val u.inv) f
  unfold clearDetPoly
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hle : s.sum (fun _ e => e) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : (Bool × Fin n × Fin n) →₀ ℕ => s.sum fun _ e => e) hs
  simp only [map_mul, map_pow, map_prod, evM, MvPolynomial.eval_C]
  rw [show MvPolynomial.eval (fun p : Fin n × Fin n => u.val p.1 p.2)
      (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det = u.val.det from hdet_ev]
  have hprod : ∏ z ∈ s.support,
      (MvPolynomial.eval (fun p : Fin n × Fin n => u.val p.1 p.2)
        (if z.1 then MvPolynomial.X z.2
         else (Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)).adjugate z.2.1 z.2.2)) ^ s z =
      u.val.det ^ (∑ z ∈ s.support, if z.1 then 0 else s z) *
      ∏ z ∈ s.support, coord u.val u.inv z ^ s z := by
    have hstep_full : ∀ (S0 : Finset (Bool × Fin n × Fin n)),
        ∏ z ∈ S0, (MvPolynomial.eval (fun p : Fin n × Fin n => u.val p.1 p.2)
          (if z.1 then MvPolynomial.X z.2
           else (Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)).adjugate z.2.1 z.2.2)) ^ s z =
        u.val.det ^ (∑ z ∈ S0, if z.1 then 0 else s z) *
        ∏ z ∈ S0, coord u.val u.inv z ^ s z := fun S0 => by
      induction S0 using Finset.induction_on with
      | empty => simp
      | @insert z S0 hz ih =>
        rw [Finset.prod_insert hz, Finset.sum_insert hz, Finset.prod_insert hz, ih]
        cases z with
        | mk b p =>
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ite_false, coord, pow_add]
            rw [show MvPolynomial.eval (fun q : Fin n × Fin n => u.val q.1 q.2)
                ((Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)).adjugate p.1 p.2) =
                u.val.det * u.inv p.1 p.2 from hadj_ev p.1 p.2, mul_pow]
            ring
          | true =>
            simp only [ite_true, coord, zero_add, MvPolynomial.eval_X]; ring
    exact hstep_full s.support
  have hle_neg : (∑ z ∈ s.support, if z.1 then 0 else s z) ≤ f.totalDegree :=
    (Finset.sum_le_sum fun z _ => by by_cases hz : z.1 <;> simp [hz]).trans hle
  rw [hprod]
  calc f.coeff s * u.val.det ^ (f.totalDegree - ∑ z ∈ s.support, if z.1 then 0 else s z) *
        (u.val.det ^ (∑ z ∈ s.support, if z.1 then 0 else s z) *
          ∏ z ∈ s.support, coord u.val u.inv z ^ s z)
      = (u.val.det ^ (f.totalDegree - ∑ z ∈ s.support, if z.1 then 0 else s z) *
          u.val.det ^ (∑ z ∈ s.support, if z.1 then 0 else s z)) *
        (f.coeff s * ∏ z ∈ s.support, coord u.val u.inv z ^ s z) := by ring
    _ = u.val.det ^ f.totalDegree *
        (f.coeff s * ∏ z ∈ s.support, coord u.val u.inv z ^ s z) := by
        rw [← pow_add, Nat.sub_add_cancel hle_neg]
    _ = u.val.det ^ f.totalDegree *
        (f.coeff s * ∏ i, coord u.val u.inv i ^ s i) := by
        congr 2
        exact Finset.prod_subset (Finset.subset_univ _) fun z _ hz => by
          simp [Finsupp.notMem_support_iff.mp hz]

/-- Every reductive group `G` given by `Model B G w D` is unimodular:
`∀ g ∈ G, det(Ad(g)) = 1` on `lieG G`. -/
theorem ad_det_eq_one {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hmd : Model B G w D)
    {g : (Matrix (Fin n) (Fin n) B)ˣ} (hg : g ∈ G) :
    LinearMap.det (adEquiv G ⟨g, hg⟩).toLinearMap = 1 := by
  obtain ⟨hpair2, hrefl_D, _, _, horth_zero⟩ := extract_root_datum_axioms w D G hmd
  -- Step 1: pick a generic cocharacter h' separating all distinct weights w i ≠ w j
  have hgen_ex : ∃ h' : Fin r → ℤ, ∀ i j : Fin n, w i ≠ w j → pair (w i - w j) h' ≠ 0 := by
    let bad : Finset (Fin r → ℤ) :=
      (Finset.univ.filter fun p : Fin n × Fin n => w p.1 ≠ w p.2).image fun p => w p.1 - w p.2
    have hnz : ∀ a ∈ bad, a ≠ 0 := by
      intro a ha; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    have aux : ∀ s : Finset (Fin r → ℤ), (∀ a ∈ s, a ≠ 0) →
        ∃ x : Fin r → ℤ, ∀ a ∈ s, pair a x ≠ 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, fun _ h => by simp at h⟩
      | @insert a s ha ih =>
        intro hne
        obtain ⟨x, hx⟩ := ih fun b hb => hne b (Finset.mem_insert_of_mem hb)
        have ha_ne : a ≠ 0 := hne a (Finset.mem_insert_self a s)
        obtain ⟨k, hk⟩ := Function.ne_iff.mp ha_ne
        let y : Fin r → ℤ := Pi.single k 1
        have hay : pair a y ≠ 0 := by simpa [y, pair, Pi.single_apply] using hk
        let badT : Finset ℤ := (insert a s).biUnion fun b =>
          if pair b y = 0 then ∅ else {-(pair b x) / pair b y}
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
        refine ⟨x + t • y, fun b hb h0 => ?_⟩
        rw [pair_add_right, pair_smul_right] at h0
        by_cases hby : pair b y = 0
        · rw [hby, mul_zero, add_zero] at h0
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact hay hby
          · exact hx b hbs h0
        · apply ht
          refine Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩
          rw [if_neg hby, Finset.mem_singleton]
          have hmul : pair b y * t = -pair b x := by linarith
          rw [show -pair b x = pair b y * t from hmul.symm, Int.mul_ediv_cancel_left _ hby]
    obtain ⟨h', hh'⟩ := aux bad hnz
    exact ⟨h', fun i j hij => hh' (w i - w j) (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩, rfl⟩)⟩
  obtain ⟨h', hh'_sep⟩ := hgen_ex
  let e : Fin n → ℤ := fun i => pair (w i) h'
  -- Step 2: bridge Model to LiuWeyl GroupData / closed / torusParam / maxT / Generic
  let GS : Set (Matrix (Fin n) (Fin n) B) := {x | ∃ u ∈ G, u.val = x}
  have hGD : LiuWeyl.WY.GroupData GS :=
    ⟨⟨1, G.one_mem, rfl⟩, fun _ ⟨u, hu, he⟩ => by
      subst he
      exact ⟨u.isUnit, ⟨u⁻¹, G.inv_mem hu, (Matrix.inv_eq_right_inv u.val_inv).symm⟩,
        fun _ ⟨v, hv, hev⟩ => by subst hev; exact ⟨u * v, G.mul_mem hu hv, rfl⟩⟩⟩
  have hcl : LiuWeyl.WG.closed GS := fun x hx hpt => by
    let u : (Matrix (Fin n) (Fin n) B)ˣ := hx.unit
    have hu_eq : u.val = x := hx.unit_spec
    have huG : u ∈ G := hmd.2.1 u fun f hf => by
      have hf' : LiuWeyl.WG.zero GS (clearDetPoly f) := by
        rintro _ ⟨y, hy, rfl⟩
        change MvPolynomial.eval (fun p : Fin n × Fin n => y.val p.1 p.2) (clearDetPoly f) = 0
        rw [eval_clearDetPoly, hf y hy, mul_zero]
      have h0 : MvPolynomial.eval (fun p : Fin n × Fin n => u.val p.1 p.2) (clearDetPoly f) = 0 := by
        rw [hu_eq]; exact hpt (clearDetPoly f) hf'
      rw [eval_clearDetPoly] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit)))
    exact ⟨u, huG, hu_eq⟩
  have hco_e : LiuWeyl.WY.co GS e := fun c => by
    let s : Fin r → Bˣ := fun k => c ^ h' k
    obtain ⟨gs, hgsG, hgs_v⟩ := hmd.2.2.2.2.1 s
    refine ⟨gs, hgsG, ?_⟩
    rw [hgs_v]; unfold Tmat LiuWeyl.WY.pt
    congr 1; funext i; unfold ev e pair
    have hzs : ∀ {α : Type} (S0 : Finset α) (u : Bˣ) (f : α → ℤ),
        u ^ (∑ x ∈ S0, f x) = ∏ x ∈ S0, u ^ f x := fun S0 u f => by
      induction S0 using Finset.induction_on with
      | empty => simp
      | insert x S0 hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]
    rw [hzs]; congr 1
    exact Finset.prod_congr rfl fun k _ => by rw [← zpow_mul, mul_comm]
  have hT_eq_Tmat : ∀ x, LiuWeyl.WY.T GS x → ∃ s : Fin r → Bˣ, x = Tmat w s := by
    rintro x ⟨⟨u, huG, rfl⟩, hdiag⟩
    apply hmd.2.2.2.2.2.1 u huG; intro s
    rw [LiuWeyl.WY.diag_eq hdiag]; unfold Tmat
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; exact mul_comm _ _
  have htor : LiuWeyl.WG.torusParam GS := fun t ht => by
    obtain ⟨s, rfl⟩ := hT_eq_Tmat t ht
    refine ⟨r, s, fun j i => w i j, fun j c => ?_, fun i => ?_⟩
    · let sj : Fin r → Bˣ := fun k => if k = j then c else 1
      obtain ⟨gs, hgsG, hgs_v⟩ := hmd.2.2.2.2.1 sj
      refine ⟨gs, hgsG, ?_⟩
      rw [hgs_v]; unfold Tmat LiuWeyl.WY.pt
      congr 1; funext i; congr 1; unfold ev
      rw [Finset.prod_eq_single j]
      · simp [sj]
      · intro k _ hk; simp [sj, hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp [Tmat, ev]
  have hmaxT : LiuWeyl.WG.maxT GS := fun x hx hcomm => by
    obtain ⟨u, huG, rfl⟩ := hx
    obtain ⟨s, hs⟩ := hmd.2.2.2.2.2.1 u huG fun s => by
      obtain ⟨gs, hgsG, hgs_v⟩ := hmd.2.2.2.2.1 s
      exact hgs_v ▸ hcomm gs.val ⟨⟨gs, hgsG, rfl⟩, by rw [hgs_v]; exact fun i j h => Matrix.diagonal_apply_ne _ h⟩
    exact ⟨⟨u, huG, rfl⟩, by rw [hs]; exact fun i j h => Matrix.diagonal_apply_ne _ h⟩
  have hgen : LiuWeyl.WC.Generic GS e := by
    intro i j hij v hv
    have hwij : w i = w j := by
      by_contra hne
      apply hh'_sep i j hne
      change pair (w i) h' - pair (w j) h' = 0 |> fun _ => _
      rw [pair_sub_left]; exact sub_eq_zero.mpr hij
    have heq_pow : ∀ c : Bˣ, c ^ v i = c ^ v j := fun c => by
      have hcomm_v : ∀ s : Fin r → Bˣ, Commute (LiuWeyl.WY.pt v c) (Tmat w s) := fun s => by
        change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext k; exact mul_comm _ _
      obtain ⟨u, huG, hu_v⟩ := hv c
      obtain ⟨s, hs⟩ := hmd.2.2.2.2.2.1 u huG fun s => hu_v.symm ▸ hcomm_v s
      have h1 := congrFun (congrFun (hu_v.symm.trans hs) i) i
      have h2 := congrFun (congrFun (hu_v.symm.trans hs) j) j
      simp [LiuWeyl.WY.pt, Tmat, hwij] at h1 h2
      exact Units.ext (by exact_mod_cast h1.trans h2.symm)
    by_contra hne
    have h1 := ev_eq_imp_eq (r := 1) (B := B) (a := fun _ => v i) (b := fun _ => v j) fun t => by
      simpa [ev] using heq_pow (t 0)
    exact hne (congrFun h1 0)
  -- Step 3: det(Ad(x)) = 1 on OpenCell e
  have hdet_open : ∀ x : (Matrix (Fin n) (Fin n) B)ˣ, ∀ hx : x ∈ G,
      LiuWeyl.WN.minor e x.val ≠ 0 →
      LinearMap.det (adEquiv G ⟨x, hx⟩).toLinearMap = 1 := by
    intro x hx hmin
    obtain ⟨p, u, hp, hu, hhp, hlu, hpu⟩ :=
      LiuWeyl.WG.gauss hGD hcl hco_e ⟨x, hx, rfl⟩ (LiuWeyl.WN.minor_ne.mp hmin)
    have hp0T : LiuWeyl.WY.T GS (LiuWeyl.WC.ray e p 0) :=
      LiuWeyl.WC.ray_diag hGD hcl htor hmaxT hco_e hgen hp hhp
    obtain ⟨s₀, hs₀⟩ := hT_eq_Tmat _ hp0T
    obtain ⟨gp, hgpG, hgp_v⟩ := hp
    obtain ⟨gp₀, hgp₀G, hgp₀_v⟩ := hp0T.1
    obtain ⟨gu, hguG, hgu_v⟩ := hu
    let gp₁ := gp * gp₀⁻¹
    have hgp₁G : gp₁ ∈ G := G.mul_mem hgpG (G.inv_mem hgp₀G)
    have hgp₁_high : ∀ i j : Fin n, e i ≤ e j → (gp₁.val - 1) i j = 0 := by
      have hp0_eq : ∀ i : Fin n, gp₀.val i i = p i i := fun i => by
        rw [hgp₀_v]; change p i i * (0 : B) ^ (e i - e i).toNat = p i i; simp
      have hp0_diag : ∀ i j : Fin n, i ≠ j → gp₀.val i j = 0 := fun i j hij => by
        rw [hgp₀_v, hs₀]; exact Matrix.diagonal_apply_ne _ hij
      have hp0_inv : ∀ i j : Fin n, gp₀.inv i j =
          if i = j then (p i i)⁻¹ else 0 := fun i j => by
        have hdiag_inv : gp₀.inv = Matrix.diagonal fun k => (p k k)⁻¹ := by
          have h1 : gp₀.val * Matrix.diagonal (fun k => (p k k)⁻¹) = 1 := by
            rw [show gp₀.val = Matrix.diagonal fun k => p k k from
              Matrix.ext fun a b => by
                by_cases h : a = b
                · subst h; simp [hp0_eq]
                · simp [h, hp0_diag a b h]]
            rw [Matrix.diagonal_mul_diagonal]
            convert Matrix.diagonal_one using 2; funext k
            have hnz : p k k ≠ 0 := fun hz => by
              have := congrFun (congrFun gp₀.val_inv k) k
              rw [Matrix.mul_apply, Finset.sum_eq_single k] at this
              · rw [hp0_eq k, hz, zero_mul, Matrix.one_apply_eq] at this; exact zero_ne_one this
              · intro l _ hl; rw [hp0_diag k l hl.symm, zero_mul]
              · intro h; exact absurd (Finset.mem_univ k) h
            exact mul_inv_cancel₀ hnz
          calc gp₀.inv = gp₀.inv * 1 := (Matrix.mul_one _).symm
            _ = gp₀.inv * (gp₀.val * Matrix.diagonal (fun k => (p k k)⁻¹)) := by rw [h1]
            _ = (gp₀.inv * gp₀.val) * Matrix.diagonal (fun k => (p k k)⁻¹) := (Matrix.mul_assoc _ _ _).symm
            _ = Matrix.diagonal (fun k => (p k k)⁻¹) := by rw [gp₀.inv_val, Matrix.one_mul]
        rw [hdiag_inv, Matrix.diagonal_apply]
      intro i j hij
      change (gp.val * gp₀.inv - 1) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [hp0_inv j j, if_pos rfl, hgp_v]
        by_cases heq : i = j
        · subst heq
          have hnz : p i i ≠ 0 := fun hz => by
            have := congrFun (congrFun gp₀.val_inv i) i
            rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
            · rw [hp0_eq i, hz, zero_mul, Matrix.one_apply_eq] at this; exact zero_ne_one this
            · intro l _ hl; rw [hp0_diag i l hl.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [mul_inv_cancel₀ hnz, Matrix.one_apply_eq, sub_self]
        · by_cases hlt : e i < e j
          · rw [hhp i j (by omega), zero_mul, Matrix.one_apply_ne heq, sub_self]
          · have h1 : e i = e j := le_antisymm hij (le_of_not_gt hlt)
            have hpij : p i j = 0 := by
              have := hp0_diag i j heq
              rw [hgp₀_v] at this; change p i j * (0 : B) ^ (e i - e j).toNat = 0 at this
              rw [h1, sub_self, Int.toNat_zero, pow_zero, mul_one] at this; exact this
            rw [hpij, zero_mul, Matrix.one_apply_ne heq, sub_self]
      · intro l _ hl; rw [hp0_inv l j, if_neg hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hgu_low : ∀ i j : Fin n, (-e) i ≤ (-e) j → (gu.val - 1) i j = 0 := by
      intro i j hij
      change gu.val i j - (1 : Matrix (Fin n) (Fin n) B) i j = 0
      rw [hgu_v, hlu i j (by change -e i ≤ -e j at hij; omega), sub_self]
    have hx_eq : (⟨x, hx⟩ : G) = ⟨gp₁, hgp₁G⟩ * ⟨gp₀, hgp₀G⟩ * ⟨gu, hguG⟩ := Subtype.ext (Units.ext (by
      change x.val = (gp.val * gp₀.inv) * gp₀.val * gu.val
      rw [mul_assoc gp.val, gp₀.inv_val, mul_one, hgp_v, hgu_v, hpu]))
    rw [hx_eq, map_mul, map_mul]
    change LinearMap.det ((adEquiv G ⟨gp₁, hgp₁G⟩).toLinearMap.comp
      ((adEquiv G ⟨gp₀, hgp₀G⟩).toLinearMap.comp (adEquiv G ⟨gu, hguG⟩).toLinearMap)) = 1
    rw [LinearMap.det_comp, LinearMap.det_comp,
      ad_det_high G e hgp₁G hgp₁_high,
      ad_det_torus w D G hmd horth_zero hpair2 hrefl_D s₀ gp₀ hgp₀G (hgp₀_v.trans hs₀),
      ad_det_high G (-e) hguG hgu_low, mul_one, mul_one]
  -- Step 4: express minor e and det(Ad) as polynomials in (x.val, x.inv), conclude by primality!
  let b := Module.Basis.ofVectorSpace B ↥(lieG G)
  let ι := Module.Basis.ofVectorSpaceIndex B ↥(lieG G)
  haveI : Finite ι := Module.Finite.finite_basis b
  haveI : Fintype ι := Fintype.ofFinite ι
  let L_mat : ι → Matrix (Fin n) (Fin n) B →ₗ[B] B := fun p =>
    let e_comp := (Submodule.exists_isCompl (lieG G)).choose
    let h_comp := (Submodule.exists_isCompl (lieG G)).choose_spec
    (b.coord p).comp ((LinearMap.fst B ↥(lieG G) ↥e_comp).comp
      (Submodule.prodEquivOfIsCompl (lieG G) e_comp h_comp).symm.toLinearMap)
  let matP : Matrix ι ι (MvPolynomial (Bool × Fin n × Fin n) B) := Matrix.of fun p q =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      MvPolynomial.C (L_mat p (Matrix.single i j 1) * (b q).val k l) *
      MvPolynomial.X (true, i, k) * MvPolynomial.X (false, l, j)
  let detP : MvPolynomial (Bool × Fin n × Fin n) B := matP.det
  have hdetP_eval : ∀ x : (Matrix (Fin n) (Fin n) B)ˣ, ∀ hx : x ∈ G,
      MvPolynomial.eval (coord x.val x.inv) detP =
      LinearMap.det (adEquiv G ⟨x, hx⟩).toLinearMap := fun x hx => by
    rw [← LinearMap.det_toMatrix b, show detP = matP.det from rfl,
      RingHom.map_det (MvPolynomial.eval (coord x.val x.inv))]
    congr 1; ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matP, Matrix.of_apply,
      map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, coord, ite_true,
      Bool.false_eq_true, ite_false, LinearMap.toMatrix_apply]
    have hL_act : L_mat p (adEquiv G ⟨x, hx⟩ (b q)).val = (b.repr (adEquiv G ⟨x, hx⟩ (b q))) p := by
      let e_comp := (Submodule.exists_isCompl (lieG G)).choose
      let h_comp := (Submodule.exists_isCompl (lieG G)).choose_spec
      have hfst : ((Submodule.prodEquivOfIsCompl (lieG G) e_comp h_comp).symm (adEquiv G ⟨x, hx⟩ (b q)).val).1 =
          adEquiv G ⟨x, hx⟩ (b q) := by
        have := (Submodule.prodEquivOfIsCompl (lieG G) e_comp h_comp).symm_apply_apply
          (adEquiv G ⟨x, hx⟩ (b q), (0 : ↥e_comp))
        simpa using congrArg Prod.fst this
      exact congrArg (b.coord p) hfst
    change _ = (b.repr (adEquiv G ⟨x, hx⟩ (b q))) p
    rw [← hL_act]
    have hdecomp : (adEquiv G ⟨x, hx⟩ (b q)).val =
        ∑ i : Fin n, ∑ j : Fin n, ((adEquiv G ⟨x, hx⟩ (b q)).val i j) • Matrix.single i j (1 : B) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · rw [Matrix.sum_apply, Finset.sum_eq_single j]
        · simp [Matrix.single_apply]
        · intro l _ hl; simp [Matrix.single_apply, hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk
        rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun l _ => ?_
        simp [Matrix.single_apply, hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_rhs => rw [hdecomp, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = (x.val * (b q).val * x.inv) i j * L_mat p (Matrix.single i j 1)
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  let minorP : MvPolynomial (Bool × Fin n × Fin n) B :=
    ∏ k : Fin n, (Matrix.of fun i j =>
      MvPolynomial.X (true, LiuWeyl.WN.incl e k i, LiuWeyl.WN.incl e k j)).det
  have hminorP_eval : ∀ x : (Matrix (Fin n) (Fin n) B)ˣ,
      MvPolynomial.eval (coord x.val x.inv) minorP = LiuWeyl.WN.minor e x.val := fun x => by
    unfold minorP LiuWeyl.WN.minor LiuWeyl.WN.principal
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [RingHom.map_det (MvPolynomial.eval (coord x.val x.inv))]
    congr 1; ext i j; simp [coord]
  have hprod_van : ∀ x ∈ G,
      MvPolynomial.eval (coord x.val x.inv) (minorP * (detP - 1)) = 0 := fun x hx => by
    rw [map_mul, map_sub, map_one, hminorP_eval, hdetP_eval x hx]
    by_cases hm : LiuWeyl.WN.minor e x.val = 0
    · rw [hm, zero_mul]
    · rw [hdet_open x hx hm, sub_self, mul_zero]
  rcases hmd.1 minorP (detP - 1) hprod_van with hmv | hdv
  · have h1 := hmv 1 G.one_mem
    rw [hminorP_eval, show (1 : (Matrix (Fin n) (Fin n) B)ˣ).val = 1 from rfl, LiuWeyl.WN.minor_one] at h1
    exact absurd h1 one_ne_zero
  · have h1 := hdv g hg
    rw [map_sub, map_one, hdetP_eval g hg, sub_eq_zero] at h1
    exact h1

end
end V4LRU.AdDet

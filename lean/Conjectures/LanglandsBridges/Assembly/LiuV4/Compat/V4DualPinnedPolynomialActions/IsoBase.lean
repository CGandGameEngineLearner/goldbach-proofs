-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoBase in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 2e245802d994863f64c2481e1248aec0334a793f.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
/- SPDX-License-Identifier: Apache-2.0
   Matrix sections adapted from Goldbach Conjectures.GeneralizedRamanujan,
   including FullLeviBySimpleRoots. Adelic sections and unrelated imports omitted. -/
/- SPDX-License-Identifier: Apache-2.0. Matrix definitions adapted from verified Goldbach sources. -/
namespace ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section
open MvPolynomial
abbrev MatGroup (n : ℕ) (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin n) F
abbrev MatrixSlot (n : ℕ) := Bool × Fin n × Fin n
abbrev Reg (n : ℕ) (F : Type) [Field F] := MvPolynomial (MatrixSlot n) F

variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}

def entriesInv (x : MatGroup n K) (i : MatrixSlot n) : K :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

def ZClosed (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ x : MatGroup n K, (∀ p : Reg n K, (∀ h ∈ H, eval (entriesInv h) p = 0) →
    eval (entriesInv x) p = 0) → x ∈ H

def ZIrreducible (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ p q : Reg n K, (∃ h ∈ H, eval (entriesInv h) p ≠ 0) →
    (∃ h ∈ H, eval (entriesInv h) q ≠ 0) →
    ∃ h ∈ H, eval (entriesInv h) p ≠ 0 ∧ eval (entriesInv h) q ≠ 0

def NormalIn (U H : Subgroup (MatGroup n K)) : Prop :=
  U ≤ H ∧ ∀ g ∈ H, ∀ x ∈ U, g*x*g⁻¹ ∈ U

def AllUnipotent (U : Subgroup (MatGroup n K)) : Prop :=
  ∀ x ∈ U, IsNilpotent (x.val - 1)

def GeomReductive (H : Subgroup (MatGroup n K)) : Prop :=
  ZClosed H ∧ ZIrreducible H ∧ ∀ U, ZClosed U → ZIrreducible U →
    NormalIn U H → AllUnipotent U → U = ⊥

def IsBorelOf (B H : Subgroup (MatGroup n K)) : Prop :=
  B ≤ H ∧ ZClosed B ∧ ZIrreducible B ∧ Group.IsSolvable B ∧
    ∀ C : Subgroup (MatGroup n K), B ≤ C → C ≤ H → ZClosed C → ZIrreducible C →
      Group.IsSolvable C → C = B

end
end ResearchSupport.Defs.Ramanujan.PinOnlyC3
namespace ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section
abbrev Weight (r : ℕ) := Fin r → ℤ
abbrev SplitPoints (r : ℕ) (K : Type) [Field K] := Fin r → Kˣ
variable {r n : ℕ} {K : Type} [Field K]
def pairing (a b : Weight r) : ℤ := ∑ i, a i * b i
def wtEval (a : Weight r) (t : SplitPoints r K) : Kˣ := ∏ i, t i ^ a i
def coEval (b : Weight r) (z : Kˣ) : SplitPoints r K := fun i => z ^ b i
theorem eval_pair (a b : Weight r) (z : Kˣ) :
    wtEval a (coEval b z) = z ^ pairing a b := by
  simp only [wtEval,coEval,pairing,← zpow_mul,mul_comm (b _)]
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
theorem pairing_comm (a b : Weight r) : pairing a b = pairing b a := by
  simp only [pairing,mul_comm]
def LaurentCoord (f : SplitPoints r K → K) : Prop :=
  ∃ (s : Finset (Weight r)) (c : Weight r → K),
    ∀ t, f t = ∑ a ∈ s, c a * (wtEval a t : K)

abbrev GLPoints (n : ℕ) (K : Type) [Field K] := Matrix.GeneralLinearGroup (Fin n) K
structure TorusChart (r : ℕ) (H : Subgroup (GLPoints n K)) where
  t : SplitPoints r K →* GLPoints n K
  inside : t.range ≤ H
  injective : Function.Injective t
  regular : ∀ i j, LaurentCoord fun x => (t x).val i j
  inverse : ∀ i, ∃ p : MvPolynomial (Bool × Fin n × Fin n) K, ∀ x,
    MvPolynomial.eval (fun b => if b.1 then (t x).val b.2.1 b.2.2
      else ((t x)⁻¹).val b.2.1 b.2.2) p = (x i : K)
  maximal : ∀ g ∈ H, (∀ x, g * t x = t x * g) → g ∈ t.range

variable {H : Subgroup (GLPoints n K)} (T : TorusChart r H)
def RootMap (B : Subgroup (GLPoints n K)) (a : Weight r) (u : K → GLPoints n K) : Prop :=
  a ≠ 0 ∧ u 0 = 1 ∧ (∀ x y, u (x+y) = u x * u y) ∧ (∀ x, u x ∈ B) ∧
  (∀ i j, ∃ p : Polynomial K, ∀ x, (u x).val i j = p.eval x) ∧
  (∃ p : MvPolynomial (Fin n × Fin n) K, ∀ x,
    MvPolynomial.eval (fun b => (u x).val b.1 b.2) p = x) ∧
  ∀ t x, T.t t * u x * (T.t t)⁻¹ = u ((wtEval a t : K) * x)

def Positive (B : Subgroup (GLPoints n K)) (a : Weight r) : Prop :=
  ∃ u, RootMap T B a u

def SimpleWeight (B : Subgroup (GLPoints n K)) (a : Weight r) : Prop :=
  Positive T B a ∧ ¬ ∃ b c, Positive T B b ∧ Positive T B c ∧ b+c = a

def CorootOf (a b : Weight r) : Prop :=
  pairing a b = 2 ∧ ∃ g ∈ H, ∀ t, g * T.t t * g⁻¹ =
    T.t (t * coEval b (wtEval a t)⁻¹)
end
end ResearchSupport.Defs.Ramanujan.PinOnlyC3
section InterfacePI

noncomputable section
namespace PI
open MvPolynomial
variable {K : Type} [Field K]
abbrev MatG (n : ℕ) (K : Type) [Field K] := Matrix.GeneralLinearGroup (Fin n) K
abbrev Slot (n : ℕ) := Bool × Fin n × Fin n

def coord {n : ℕ} (x : MatG n K) (i : Slot n) : K :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

def RegOn {X I : Type} (c : X → I → K) (f : X → K) : Prop :=
  ∃ p : MvPolynomial I K, ∀ x, f x = eval (c x) p
end PI
end
end InterfacePI
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.PinOnlyC3 Field
open IntermediateField Filter
open Matrix.GeneralLinearGroup
noncomputable section
namespace InnerForms
variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}
open MvPolynomial hiding map

def block {R : Type} (t : MatrixSlot n → R) (b : Bool) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => t (b,i,j)

def newVars (l r : MatGroup n K) : MatrixSlot n → Reg n K :=
  let f : K →+* Reg n K := C
  fun t => ((if t.1 then (map f l).val else (map f r⁻¹).val) *
    block (X : MatrixSlot n → Reg n K) t.1 * (if t.1 then (map f r).val else (map f l⁻¹).val)) t.2.1 t.2.2

def changeVars (l r : MatGroup n K) : Reg n K →+* Reg n K :=
  eval₂Hom C (newVars l r)

lemma change_eval {R : Type} [CommRing R] (l r : MatGroup n K) (f : K →+* R)
    (t : MatrixSlot n → R) (p : Reg n K) :
    eval₂Hom f t (changeVars l r p) =
      eval₂Hom f (fun i => ((if i.1 then (map f l).val else (map f r⁻¹).val) *
        block t i.1 * (if i.1 then (map f r).val else (map f l⁻¹).val)) i.2.1 i.2.2) p := by
  unfold changeVars newVars
  dsimp only
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · exact RingHom.ext fun a => eval₂Hom_C _ _ _
  funext i
  cases i with
  | mk b z =>
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, block,
      map_sum, map_mul, Matrix.of_apply, Matrix.GeneralLinearGroup.map_apply, eval₂Hom_C, eval₂Hom_X']

lemma change_points (l r : MatGroup n K) (f : K →+* L) (x : MatGroup n L)
    (p : Reg n K) : eval₂Hom f (entriesInv x) (changeVars l r p) =
      eval₂Hom f (entriesInv (map f l * x * map f r)) p := by
  rw [change_eval]
  apply eval₂Hom_congr rfl _ rfl
  funext i
  rcases i with ⟨b,i,j⟩
  cases b
  · simp only [entriesInv, Bool.false_eq_true, ↓reduceIte, mul_inv_rev, map_inv,
      ← mul_assoc, Units.val_mul]
    rfl
  · rfl

lemma change_cancel (l r : MatGroup n K) (p : Reg n K) :
    changeVars l r (changeVars l⁻¹ r⁻¹ p) = p := by
  suffices h : (changeVars l r).comp (changeVars l⁻¹ r⁻¹) = RingHom.id _ from
    DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [changeVars]
  rintro ⟨b,i,j⟩
  rw [RingHom.comp_apply]
  let f : K →+* Reg n K := C
  rw [show changeVars l r = eval₂Hom C (newVars l r) from rfl, change_eval]
  cases b <;> simp only [RingHom.id_apply, eval₂Hom_X', Bool.false_eq_true, ↓reduceIte,
    inv_inv, map_inv]

  · change ((map f r).val * (((map f r)⁻¹).val * block (X : MatrixSlot n → Reg n K) false * ((map f l)⁻¹).val) *
      (map f l).val) i j = _
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.inv_mul, mul_one]
    rfl
  · change (((map f l)⁻¹).val * ((map f l).val * block (X : MatrixSlot n → Reg n K) true * (map f r).val) *
      ((map f r)⁻¹).val) i j = _
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
    rfl

lemma id_map (y : MatGroup n K) : map (RingHom.id K) y = y :=
  Units.ext (Matrix.ext fun _ _ => rfl)

lemma change_ev (l r x : MatGroup n K) (p : Reg n K) :
    eval (entriesInv x) (changeVars l r p) = eval (entriesInv (l * x * r)) p := by
  simpa only [id_map] using! change_points l r (RingHom.id K) x p

def zeros {ι : Type} (T : Set (ι → K)) := vanishingIdeal K T

lemma zeros_mem {ι : Type} {T : Set (ι → K)} {p : MvPolynomial ι K} :
    p ∈ zeros T ↔ ∀ t ∈ T, eval t p = 0 := by
  simp only [zeros, mem_vanishingIdeal_iff, aeval_eq_eval]

lemma recover_entries (t : MatrixSlot n → K)
    (h : ∀ p : Reg n K, (∀ x : MatGroup n K, eval (entriesInv x) p = 0) → eval t p = 0) :
    ∃ x : MatGroup n K, entriesInv x = t := by
  have he (b : Bool) : block t b * block t (!b) = 1 := by
    ext i j
    let p : Reg n K := (∑ k, X (b,i,k) * X (!b,k,j)) -
      C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have e (y : MatrixSlot n → K) : eval y p = 0 ↔
        (block y b * block y (!b)) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
      simp [p, sub_eq_zero, block, Matrix.mul_apply]
    apply (e t).mp
    apply h
    intro x
    apply (e _).mpr
    cases b
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) (Units.inv_mul x)
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) (Units.mul_inv x)
  refine ⟨⟨block t true,block t false,he true,he false⟩,?_⟩
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl

def Irr (T : Set (MatGroup n K)) : Prop :=
  ∀ p q : Reg n K, (∃ x ∈ T, eval (entriesInv x) p ≠ 0) →
    (∃ x ∈ T, eval (entriesInv x) q ≠ 0) →
    ∃ x ∈ T, eval (entriesInv x) p ≠ 0 ∧ eval (entriesInv x) q ≠ 0

lemma irr_prime {T : Set (MatGroup n K)} (h : Irr T) (h1 : (1 : MatGroup n K) ∈ T) :
    (zeros (entriesInv '' T)).IsPrime := by
  constructor
  · intro he
    have h' : (1 : Reg n K) ∈ zeros (entriesInv '' T) := by rw [he]; exact Submodule.mem_top
    simpa using zeros_mem.mp h' _ (Set.mem_image_of_mem _ h1)
  intro p q hpq
  by_contra! hn
  simp only [zeros_mem, Set.forall_mem_image] at hn
  push Not at hn
  obtain ⟨x,hx,hp,hq⟩ := h p q hn.1 hn.2
  exact (mul_ne_zero hp hq) ((map_mul (eval (entriesInv x)) p q).symm.trans
    (zeros_mem.mp hpq _ (Set.mem_image_of_mem _ hx)))

def identityPart (D : Subgroup (MatGroup n K)) :=
  {x | ∃ T : Set (MatGroup n K), Irr T ∧ T ⊆ D ∧ 1 ∈ T ∧ x ∈ T}

lemma irr_prod {S T : Set (MatGroup n K)} (hs : Irr S) (ht : Irr T) :
    Irr (Set.image2 (· * ·) S T) := by
  rintro p q ⟨_,⟨a,ha,b,hb,rfl⟩,hp⟩ ⟨_,⟨c,hc,d,hd,rfl⟩,hq⟩
  obtain ⟨x,hx,h1,h2⟩ := hs (changeVars 1 b p) (changeVars 1 d q)
    ⟨a,ha,by rwa [change_ev,one_mul]⟩ ⟨c,hc,by rwa [change_ev,one_mul]⟩
  rw [change_ev,one_mul] at h1 h2
  obtain ⟨y,hy,h3,h4⟩ := ht (changeVars x 1 p) (changeVars x 1 q)
    ⟨b,hb,by rwa [change_ev,mul_one]⟩ ⟨d,hd,by rwa [change_ev,mul_one]⟩
  rw [change_ev,mul_one] at h3 h4
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,h3,h4⟩

lemma irr_part (D : Subgroup (MatGroup n K)) : Irr (identityPart D) := by
  rintro p q ⟨x,⟨S,hs,hsD,hs1,hx⟩,hp⟩ ⟨y,⟨T,ht,htD,ht1,hy⟩,hq⟩
  have h := irr_prod hs ht
  obtain ⟨z,hz,hz'⟩ := h p q ⟨x,⟨x,hx,1,ht1,mul_one _⟩,hp⟩ ⟨y,⟨1,hs1,y,hy,one_mul _⟩,hq⟩
  refine ⟨z,⟨_,h,?_,⟨1,hs1,1,ht1,one_mul _⟩,hz⟩,hz'⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact D.mul_mem (hsD ha) (htD hb)

def shift (l r : MatGroup n K) : Reg n K ≃ₐ[K] Reg n K where
  __ := changeVars l r
  invFun := changeVars l⁻¹ r⁻¹
  left_inv p := by simpa only [inv_inv] using! change_cancel l⁻¹ r⁻¹ p
  right_inv p := change_cancel l r p
  commutes' _ := eval₂Hom_C _ _ _

def van (T : Set (MatGroup n K)) := zeros (entriesInv '' T)

lemma mem_van {T : Set (MatGroup n K)} {p : Reg n K} :
    p ∈ van T ↔ ∀ x ∈ T, eval (entriesInv x) p = 0 := by
  simp only [van,zeros_mem,Set.forall_mem_image]

lemma shift_ideal (S T : Set (MatGroup n K)) (l r : MatGroup n K)
    (e : ∀ x, x ∈ T ↔ l*x*r ∈ S) :
    van T = Ideal.map (shift l r : Reg n K →ₐ[K] Reg n K) (van S) := by
  have he (p) : shift l r p ∈ van T ↔ p ∈ van S := by
    rw [mem_van,mem_van]
    simp only [show ∀ p, shift l r p = changeVars l r p from fun _ => rfl,change_ev,e]
    constructor
    · intro h x hx
      have hh := h (l⁻¹*x*r⁻¹)
      rw [← mul_assoc,mul_inv_cancel_left,inv_mul_cancel_right] at hh
      exact hh hx
    exact fun h _ => h _
  ext p
  rw [Ideal.mem_map_iff_of_surjective (shift l r).toAlgHom (shift l r).surjective]
  constructor
  · intro h
    exact ⟨_,(he _).mp (by rwa [AlgEquiv.apply_symm_apply]),(shift l r).apply_symm_apply p⟩
  rintro ⟨a,ha,rfl⟩
  exact (he _).mpr ha

lemma generic_smooth (K R : Type) [Field K] [PerfectField K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FinitePresentation K R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Smooth K (Localization.Away f) := by
  have h : Algebra.IsSmoothAt K (⊥ : Ideal R) := by
    have : Algebra.EssFiniteType R (FractionRing R) :=
      Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
    have := Algebra.EssFiniteType.comp K R (FractionRing R)
    have h : IsLocalization (⊥ : Ideal R).primeCompl (FractionRing R) := by
      rw [Ideal.primeCompl_bot]
      infer_instance
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal R).primeCompl (FractionRing R)
        (Localization.AtPrime (⊥ : Ideal R))).restrictScalars K)
  exact Algebra.IsSmoothAt.exists_notMem_smooth K ⊥

lemma smooth_geom [IsAlgClosed K] (D : Subgroup (MatGroup n K))
    (hi : Irr (D : Set (MatGroup n K))) (hc : ZClosed D) :
    Algebra.Smooth K (Reg n K ⧸ van (D : Set (MatGroup n K))) := by
  let T := (D : Set (MatGroup n K))
  let P := van T
  have : P.IsPrime := irr_prime hi D.one_mem
  let R := Reg n K ⧸ P
  let π := Ideal.Quotient.mk P
  have hf : Algebra.FinitePresentation K R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,h,hs⟩ := generic_smooth K R
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective f
  have hy : ∃ y ∈ D, eval (entriesInv y) p ≠ 0 := by
    by_contra! hh
    exact h (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_van.mpr hh))
  obtain ⟨y,hy,hp⟩ := hy
  refine ⟨?_,hf⟩
  change Algebra.FormallySmooth K R
  rw [← Algebra.smoothLocus_eq_univ_iff,Set.eq_univ_iff_forall]
  intro m
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ m.isPrime.ne_top
  have hN := Ideal.comap_isMaximal_of_surjective (K := M) π Ideal.Quotient.mk_surjective
  obtain ⟨t,ht⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hN
  have he (q) : π q ∈ M ↔ eval t q = 0 := by
    change q ∈ Ideal.comap π M ↔ _
    rw [ht,mem_vanishingIdeal_singleton_iff,aeval_eq_eval]
  have hv (q) (hq : ∀ x ∈ D, eval (entriesInv x) q = 0) : eval t q = 0 := by
    rw [← he,show π q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (mem_van.mpr hq)]
    exact M.zero_mem
  obtain ⟨x,rfl⟩ := recover_entries t fun q hq => hv q fun x _ => hq x
  have hx := hc x hv
  let l := y*x⁻¹
  have hl := D.mul_mem hy (D.inv_mem hx)
  have heq := shift_ideal T T l 1 (by
    intro z
    rw [mul_one]
    exact (Subgroup.mul_mem_cancel_left D hl).symm)
  let e : R ≃ₐ[K] R := Ideal.quotientEquivAlg P P (shift l 1) heq
  have hn : e (π p) ∉ M := by
    change π (changeVars l 1 p) ∉ M
    rwa [he,change_ev,mul_one,show l * x = y from inv_mul_cancel_right y x]
  have ha : Algebra.Smooth K (Localization.Away (e (π p))) :=
    Algebra.Smooth.of_equiv (IsLocalization.algEquivOfAlgEquiv (Localization.Away (π p))
      (Localization.Away (e (π p))) e (Submonoid.map_powers e (π p)))
  exact Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr ha
    ((PrimeSpectrum.mem_basicOpen _ _).mpr (fun h => hn (hm h)))

end InnerForms
end
section
noncomputable section
namespace PI.CQ
variable {K : Type} [Field K] {n : ℕ}
def character (a : Fin n → ℤ) (t : Fin n → Kˣ) : Kˣ := ∏ i, t i ^ a i

theorem character_add (e b : Fin n → ℤ) (t : Fin n → Kˣ) :
    character (e+b) t = character e t * character b t := by
  simp only [character,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem character_single (k : Fin n) (r : ℤ) (t : Fin n → Kˣ) :
    character (Pi.single k r) t = t k ^ r := by
  rw [character,Finset.prod_eq_single_of_mem k (Finset.mem_univ k),Pi.single_eq_same]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi,zpow_zero]

def charHom (K : Type) [Field K] (e : Fin n → ℤ) : (Fin n → Kˣ) →* K where
  toFun t := (character e t).val
  map_one' := by simp [character]
  map_mul' t u := by
    simp only [character,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib,Units.val_mul]

theorem zpow_unique [Infinite K] {a b : ℤ} (h : ∀ z : Kˣ, z ^ a = z ^ b) : a = b := by
  have bad (m p : ℤ) (hlt : m < p) (he : ∀ z : Kˣ, z ^ m = z ^ p) : False := by
    let r := (p-m).toNat
    have hr : 0 < r := by unfold r; omega
    have hp : (Polynomial.X : Polynomial K)^r = 1 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ (α := K)).sdiff (Set.finite_singleton 0) |>.mono
      rintro t ⟨_,ht⟩
      let z := Units.mk0 t (show t ≠ 0 from ht)
      have hz : z ^ r = 1 := by
        rw [← zpow_natCast,show (r : ℤ) = p-m by unfold r; omega,zpow_sub,← he z,mul_inv_cancel]
      change Polynomial.eval t _ = _
      rw [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
      exact (Units.val_pow_eq_pow_val z r).symm.trans (congrArg Units.val hz)
    have h0 := congrArg (Polynomial.eval 0) hp
    simp [zero_pow hr.ne'] at h0
  rcases lt_trichotomy a b with ha|ha|ha
  · exact (bad a b ha h).elim
  · exact ha
  exact (bad b a ha (fun z => (h z).symm)).elim

theorem character_unique [Infinite K] {a b : Fin n → ℤ}
    (h : ∀ t : Fin n → Kˣ, (character a t).val = (character b t).val) : a = b := by
  funext k
  apply zpow_unique (K := K)
  intro z
  let t := fun i : Fin n => if i = k then z else 1
  have he (e : Fin n → ℤ) : character e t = z ^ e k := by
    rw [character,Finset.prod_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [t]
    intro i _ hi
    simp [t,hi]
  rw [← he a,← he b]
  exact Units.ext (h t)

theorem char_independent [Infinite K] :
    LinearIndependent K (fun (e : Fin n → ℤ) (t : Fin n → Kˣ) => (character e t).val) := by
  have hi : Function.Injective (charHom (n := n) K) := by
    intro a b hab
    exact character_unique (K := K) fun t => DFunLike.congr_fun hab t
  exact (linearIndependent_monoidHom (Fin n → Kˣ) K).comp _ hi

end PI.CQ
end
end
section CQTangPair

/-! Elementary base change for polynomial functions on two sets of points.
Finite sums of separated variables suffice, including over square-zero rings. -/
noncomputable section
namespace PI.CQ.Tangent

open MvPolynomial
variable {K I X Y T : Type} [Field K] [CommRing T] [Algebra K T] {n : ℕ}

section Ring
variable (c : X → I → K)

abbrev funcs := (aeval (R := K) (fun i x => c x i)).range

abbrev fn : MvPolynomial I K →ₐ[K] funcs c :=
  (aeval (R := K) (fun i x => c x i)).rangeRestrict

theorem at_fn (p : MvPolynomial I K) (x : X) : (fn c p).val x = eval (c x) p :=
  comp_aeval_apply (fun i x => c x i) (Pi.evalAlgHom K (fun _ : X => K) x) p

theorem onto_fn : Function.Surjective (fn c) := AlgHom.rangeRestrict_surjective _

theorem funcs_finite [Finite I] : Algebra.FiniteType K (funcs c) := by
  rw [funcs,aeval_range]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end Ring

section Pair
variable {A : Subalgebra K (X → K)} {B : Subalgebra K (Y → K)}
variable (α : A →ₐ[K] T) (β : B →ₐ[K] T)

def Pair (f : X → Y → K) (z : T) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → A) (b : J → B),
    (∀ x y, f x y = ∑ i, (a i).val x * (b i).val y) ∧ z = ∑ i, α (a i) * β (b i)

variable {α β}

theorem sum_zero {J : Type} [Fintype J] (a : J → A) (b : J → B)
    (h : ∀ x y, ∑ i, (a i).val x * (b i).val y = 0) :
    ∑ i, α (a i) * β (b i) = 0 := by
  let U := Submodule.span K (Set.range fun i => α (a i))
  have : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range _)
  let e (i : J) : U := ⟨α (a i), Submodule.subset_span ⟨i,rfl⟩⟩
  have hs (y : Y) : ∑ i, (b i).val y • e i = 0 := by
    have ha : ∑ i, (b i).val y • a i = 0 := by
      apply Subtype.ext
      funext x
      let ε := (Pi.evalAlgHom K (fun _ : X => K) x).comp A.val
      change ε _ = ε 0
      rw [map_sum,map_zero]
      simp only [map_smul,smul_eq_mul]
      rw [← h x y]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    apply U.subtype_injective
    simpa only [map_sum,map_smul,map_zero] using! congrArg α ha
  let D := Module.finBasis K U
  have hb (k) : ∑ i, D.coord k (e i) • b i = 0 := by
    apply Subtype.ext
    funext y
    let ε := (Pi.evalAlgHom K (fun _ : Y => K) y).comp B.val
    change ε _ = ε 0
    rw [map_sum,map_zero]
    simp only [map_smul,smul_eq_mul]
    have hy := congrArg (D.coord k) (hs y)
    rw [map_sum,map_zero] at hy
    simp only [map_smul,smul_eq_mul] at hy
    rw [← hy]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hex (i) : α (a i) = ∑ k, D.coord k (e i) • (D k).val := by
    simpa only [map_sum,map_smul,Module.Basis.coord_apply] using!
      congrArg U.subtype (D.sum_repr (e i)).symm
  simp only [hex,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz := congrArg β (hb k)
  rw [map_sum,map_zero] at hz
  rw [← mul_zero (D k).val,← hz,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_mul_assoc,mul_smul_comm]

variable {f g : X → Y → K} {z w : T}

theorem Pair.add (h : Pair α β f z) (k : Pair α β g w) :
    Pair α β (fun x y => f x y + g x y) (z+w) := by
  obtain ⟨I,fi,a,b,h,rfl⟩ := h
  obtain ⟨J,fj,c,d,k,rfl⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,fun x y => ?_,?_⟩
  · change f x y + g x y = _
    rw [Fintype.sum_sum_type,h,k]
    rfl
  rw [Fintype.sum_sum_type]
  rfl

theorem Pair.mul (h : Pair α β f z) (k : Pair α β g w) :
    Pair α β (fun x y => f x y * g x y) (z*w) := by
  obtain ⟨I,fi,a,b,h,rfl⟩ := h
  obtain ⟨J,fj,c,d,k,rfl⟩ := k
  refine ⟨I × J,inferInstance,fun ij => a ij.1 * c ij.2,fun ij => b ij.1 * d ij.2,
    fun x y => ?_,?_⟩
  · change f x y * g x y = _
    rw [Fintype.sum_prod_type,h,k,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_mul,mul_mul_mul_comm]

theorem Pair.left (a : A) : Pair α β (fun x _ => a.val x) (α a) := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => 1,fun x y => ?_,?_⟩ <;> simp

theorem Pair.const (c : K) : Pair α β (fun _ _ => c) (algebraMap K T c) := by
  rw [← α.commutes c]
  exact Pair.left (algebraMap K A c)

theorem Pair.transfer (h : Pair α β f z) (a : A) (ha : ∀ x y, f x y = a.val x) :
    z = α a := by
  have hy := h.add (Pair.left (-a))
  obtain ⟨J,fj,u,v,hf,hz⟩ := hy
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg,← map_neg]
  rw [show z + α (-a) = ∑ i, α (u i) * β (v i) from hz]
  exact sum_zero u v (fun x y => by
    rw [← hf]
    change f x y + -(a.val x) = 0
    rw [ha,add_neg_cancel])

theorem pair_eval {L : Type} (x : X → Y → L → K) (t : L → T)
    (hx : ∀ i, Pair α β (fun a b => x a b i) (t i)) (p : MvPolynomial L K) :
    Pair α β (fun a b => eval (x a b) p) (aeval t p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,aeval_C]
    exact Pair.const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,aeval_X]
    exact hp.mul (hx i)
end Pair

def mulPoint {R : Type} [CommRing R] (x y : Slot n → R) (i : Slot n) : R :=
  if i.1 then ∑ k, x (true,i.2.1,k) * y (true,k,i.2.2)
  else ∑ k, x (false,k,i.2.2) * y (false,i.2.1,k)

theorem mul_coord (x y : MatG n K) : coord (x*y) = mulPoint (coord x) (coord y) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp only [coord,mulPoint,Bool.false_eq_true,↓reduceIte,mul_inv_rev,
    Units.val_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_product {A : Subalgebra K (X → K)} {B : Subalgebra K (Y → K)}
    (α : A →ₐ[K] T) (β : B →ₐ[K] T) (x : X → MatG n K) (y : Y → MatG n K)
    (u : Slot n → A) (v : Slot n → B) (hu : ∀ a i, coord (x a) i = (u i).val a)
    (hv : ∀ b i, coord (y b) i = (v i).val b) (p : MvPolynomial (Slot n) K) :
    Pair α β (fun a b => eval (coord (x a * y b)) p)
      (aeval (mulPoint (α ∘ u) (β ∘ v)) p) := by
  apply pair_eval
  rintro ⟨b,i,j⟩
  cases b
  · refine ⟨Fin n,inferInstance,fun k => u (false,k,j),fun k => v (false,i,k),
      fun a b => ?_,rfl⟩
    simp only [mul_coord,mulPoint,Bool.false_eq_true,↓reduceIte,hu,hv]
  refine ⟨Fin n,inferInstance,fun k => u (true,i,k),fun k => v (true,k,j),
    fun a b => ?_,rfl⟩
  simp only [mul_coord,mulPoint,↓reduceIte,hu,hv]

section Subgroup

open ResearchSupport.Defs.Ramanujan.PinOnlyC3

abbrev OG (n : ℕ) (K : Type) [Field K] := funcs (coord (n := n) (K := K))
abbrev OH (H : Subgroup (MatG n K)) := funcs (fun h : H => coord h.val)

def atPoint (A : Subalgebra K (X → K)) (x : X) : A →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : X => K) x).comp A.val

variable (H : Subgroup (MatG n K))

theorem smooth_H [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H) :
    Algebra.FormallySmooth K (OH H) := by
  let u := fun h : H => coord h.val
  have he : RingHom.ker (fn u) = InnerForms.van (H : Set (MatG n K)) := by
    ext p
    rw [InnerForms.mem_van]
    change fn u p = 0 ↔ _
    constructor
    · intro h x hx
      have h' := congrArg (fun r : OH H => r.val ⟨x,hx⟩) h
      rw [at_fn] at h'
      exact h'
    intro h
    apply Subtype.ext
    funext x
    rw [at_fn]
    exact h x.val x.property
  have : Algebra.FormallySmooth K (MvPolynomial (Slot n) K ⧸ RingHom.ker (fn u)) := by
    rw [he]
    exact (InnerForms.smooth_geom H hi hc).1
  exact Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective (onto_fn u))

end Subgroup

end PI.CQ.Tangent
end

end CQTangPair
section SSInsepAlgebra

/-! Descent along a morphism of affine varieties whose fibres are separated
by a given family of functions. The tensor square measures the difference
of the two pullbacks. -/
noncomputable section
namespace PI.SS

open scoped TensorProduct

section Nullstellensatz

variable {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A]

theorem nilpotent_of_vanishes (x : A) (h : ∀ φ : A →ₐ[K] K, φ x = 0) :
    IsNilpotent x := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ Ideal.radical (⊥ : Ideal A) := by
    rw [Ideal.radical_eq_jacobson]
    refine Ideal.mem_sInf.mpr ?_
    rintro m ⟨_, hm⟩
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
    let φ : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply φ.injective
    rw [map_zero]
    exact h (φ.comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, Ideal.mem_bot.mp hn⟩

end Nullstellensatz
end PI.SS
end

end SSInsepAlgebra

section SSInsepPoints

/-! The coordinate algebra of a closed matrix subgroup. Both a matrix
and its inverse are among the coordinates. -/
noncomputable section
namespace PI.SS

open MvPolynomial
open ResearchSupport.Defs.Ramanujan

variable {K : Type} [Field K]

section Coordinates

variable {G I J : Type} (c : G → I → K)

def regAlg : Subalgebra K (G → K) :=
  Algebra.adjoin K (Set.range fun i g => c g i)

theorem reg_finite [Finite I] : Algebra.FiniteType K (regAlg c) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

def regGen (i : I) : regAlg c :=
  ⟨fun g => c g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem eval_at (v : I → G → K) (p : MvPolynomial I K) (g : G) :
    aeval v p g = eval (fun i => v i g) p := by
  exact comp_aeval_apply v (Pi.evalAlgHom K (fun _ : G => K) g) p

theorem mem_regAlg (f : G → K) : f ∈ regAlg c ↔ RegOn c f := by
  rw [regAlg, ← aeval_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun g => eval_at _ _ _⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, funext fun g => (eval_at _ p g).trans (hp g).symm⟩

theorem regAlg_le {b : G → J → K} (hb : ∀ j, RegOn c (fun g => b g j)) :
    regAlg b ≤ regAlg c := by
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  exact (mem_regAlg _ _).mpr (hb j)

theorem ev_regGen (p : MvPolynomial I K) (g : G) :
    (aeval (regGen c) p).val g = eval (c g) p := by
  exact comp_aeval_apply (regGen c)
    ((Pi.evalAlgHom K (fun _ : G => K) g).comp (regAlg c).val) p

theorem regAlg_ext {φ ψ : regAlg c →ₐ[K] K}
    (he : ∀ i, φ (regGen c i) = ψ (regGen c i)) : φ = ψ := by
  apply AlgHom.ext
  intro f
  obtain ⟨p, hp⟩ := (mem_regAlg c _).mp f.property
  have hf : f = aeval (regGen c) p :=
    Subtype.ext (funext fun g => (hp g).trans (ev_regGen c p g).symm)
  rw [hf, comp_aeval_apply, comp_aeval_apply, funext he]

end Coordinates

section Matrices

variable {n : ℕ} {H : Subgroup (MatG n K)}

abbrev hcvar (H : Subgroup (MatG n K)) := fun h : H => coord h.val

theorem domain_of_irred (hi : PinOnlyC3.ZIrreducible H) : IsDomain (regAlg (hcvar H)) := by
  have nz (f : regAlg (hcvar H)) (hf : f ≠ 0) :
      ∃ p : MvPolynomial (Slot n) K, (∀ h : H, f.val h = eval (coord h.val) p) ∧
        ∃ h ∈ H, eval (coord h) p ≠ 0 := by
    obtain ⟨p, hp⟩ := (mem_regAlg (hcvar H) _).mp f.property
    refine ⟨p, hp, ?_⟩
    by_contra! he
    exact hf (Subtype.ext <| funext fun h => (hp h).trans (he _ h.property))
  have : NoZeroDivisors (regAlg (hcvar H)) := by
    constructor
    intro a b hab
    by_contra! hn
    obtain ⟨p, hp, hp'⟩ := nz a hn.1
    obtain ⟨q, hq, hq'⟩ := nz b hn.2
    obtain ⟨g, hg, h₁, h₂⟩ := hi p q hp' hq'
    have hz : a.val ⟨g,hg⟩ * b.val ⟨g,hg⟩ = 0 := congrArg
      (fun z : regAlg (hcvar H) => z.val ⟨g,hg⟩) hab
    rw [hp, hq] at hz
    exact mul_ne_zero h₁ h₂ hz
  exact NoZeroDivisors.to_isDomain _

theorem closed_coordinates (hcl : PinOnlyC3.ZClosed H) (y : Slot n → K)
    (hy : ∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
      eval y p = 0) :
    ∃ h : H, coord h.val = y := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => y (true,i,j)
  let N : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => y (false,i,j)
  have hMN : M * N = 1 := by
    ext i j
    let p : MvPolynomial (Slot n) K :=
      (∑ k : Fin n, X (true,i,k) * X (false,k,j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have hp (h : H) : eval (coord h.val) p = 0 := by
      simp only [p, map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]
      exact congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j) h.val.val_inv
    have h := hy p hp
    simp only [p, map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at h
    exact h
  let g : MatG n K := Units.mkOfMulEqOne M N hMN
  have he : coord g = y := by
    funext i
    obtain ⟨t,i,j⟩ := i
    cases t <;> rfl
  refine ⟨⟨g,hcl g ?_⟩,he⟩
  intro p hp
  change eval (coord g) p = 0
  rw [he]
  exact hy p fun h => hp _ h.property

theorem closed_point (hcl : PinOnlyC3.ZClosed H) (φ : regAlg (hcvar H) →ₐ[K] K) :
    ∃ h : H, ∀ f : regAlg (hcvar H), φ f = f.val h := by
  let y := fun i => φ (regGen (hcvar H) i)
  have hy (p : MvPolynomial (Slot n) K) (hp : ∀ h : H, eval (coord h.val) p = 0) :
      eval y p = 0 := by
    have hz : aeval (regGen (hcvar H)) p = 0 :=
      Subtype.ext <| funext fun h => (ev_regGen (hcvar H) p h).trans (hp h)
    change aeval (fun i => φ (regGen (hcvar H) i)) p = 0
    rw [← comp_aeval_apply, hz, map_zero]
  obtain ⟨h, he⟩ := closed_coordinates hcl y hy
  let ψ := (Pi.evalAlgHom K (fun _ : H => K) h).comp (regAlg (hcvar H)).val
  have heq : φ = ψ := regAlg_ext _ fun i => congrFun he.symm i
  exact ⟨h, fun f => DFunLike.congr_fun heq f⟩

end Matrices
end PI.SS
end

end SSInsepPoints
section SSBlockSeries

/-! Finite families of irreducible regular representations detecting
unipotence.  At an invariant proper subspace we use both its restriction
and its quotient; no invariant splitting is assumed. -/
noncomputable section
namespace PI.SS

open Module

variable {G I K : Type} [Group G] [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

def Regular (c : G → I → K) (σ : G →* End K V) : Prop :=
  ∀ (v : V) (ℓ : V →ₗ[K] K),
    RegOn c (fun g => ℓ (σ g v)) ∧ RegOn c (fun g => ℓ (σ g⁻¹ v))

def Stable (σ : G →* End K V) (W : Submodule K V) : Prop :=
  ∀ g : G, ∀ v ∈ W, σ g v ∈ W

variable {c : G → I → K} {σ : G →* End K V} {W : Submodule K V}

def subAction (hs : Stable σ W) : G →* End K W where
  toFun g := (σ g).restrict (hs g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ (g * h) x.val = σ g (σ h x.val)
    rw [map_mul]
    rfl

lemma Regular.subAction (h : Regular c σ) (hs : Stable σ W) :
    Regular c (SS.subAction hs) := by
  intro v ℓ
  obtain ⟨L, rfl⟩ := ℓ.exists_extend
  exact h v.val L

end PI.SS
end

end SSBlockSeries

section SSRad

/-! Finiteness of normal unipotent subgroups via the irreducible identity component. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 MvPolynomial InnerForms

namespace PI.SS
variable {K : Type} [Field K] {n : ℕ}

lemma irr_translate {T : Set (MatG n K)} (hi : Irr T) (l r : MatG n K) :
    Irr ((fun x => l * x * r) '' T) := by
  rintro p q ⟨_,⟨x,hx,rfl⟩,hp⟩ ⟨_,⟨y,hy,rfl⟩,hq⟩
  obtain ⟨z,hz,hp',hq'⟩ := hi (changeVars l r p) (changeVars l r q)
    ⟨x,hx,by rwa [change_ev]⟩ ⟨y,hy,by rwa [change_ev]⟩
  exact ⟨_,⟨z,hz,rfl⟩,by rwa [change_ev] at hp',by rwa [change_ev] at hq'⟩

lemma part_subset (D : Subgroup (MatG n K)) : identityPart D ⊆ D := by
  rintro _ ⟨_,_,h,_,hx⟩
  exact h hx

lemma one_part (D : Subgroup (MatG n K)) : (1 : MatG n K) ∈ identityPart D := by
  refine ⟨{1},?_,Set.singleton_subset_iff.mpr D.one_mem,rfl,rfl⟩
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst x y
  exact ⟨1,rfl,hp,hq⟩

def partGroup (D : Subgroup (MatG n K)) : Subgroup (MatG n K) where
  carrier := identityPart D
  one_mem' := one_part D
  mul_mem' := by
    intro x y hx hy
    refine ⟨_,irr_prod (irr_part D) (irr_part D),?_,⟨1,one_part D,1,one_part D,one_mul _⟩,
      ⟨x,hx,y,hy,rfl⟩⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact D.mul_mem (part_subset D ha) (part_subset D hb)
  inv_mem' := by
    intro x hx
    refine ⟨_,irr_translate (irr_part D) x⁻¹ 1,?_,⟨x,hx,by simp⟩,⟨1,one_part D,by simp⟩⟩
    rintro _ ⟨a,ha,rfl⟩
    exact D.mul_mem (D.mul_mem (D.inv_mem (part_subset D hx)) (part_subset D ha)) D.one_mem

lemma part_closed (D : Subgroup (MatG n K)) (hc : ZClosed D) :
    ZClosed (partGroup D) := by
  intro x hx
  have hd : x ∈ D := hc x fun p hp => hx p fun _ ha => hp _ (part_subset D ha)
  have hw (p : Reg n K) (h : ∃ a ∈ insert x (identityPart D), eval (entriesInv a) p ≠ 0) :
      ∃ a ∈ identityPart D, eval (entriesInv a) p ≠ 0 := by
    obtain ⟨a,ha,hp⟩ := h
    rcases ha with rfl | ha
    · by_contra! h
      exact hp (hx p h)
    exact ⟨a,ha,hp⟩
  refine ⟨insert x (identityPart D),?_,Set.insert_subset hd (part_subset D),
    Set.mem_insert_of_mem _ (one_part D),Set.mem_insert _ _⟩
  intro p q hp hq
  obtain ⟨a,ha,h⟩ := irr_part D _ _ (hw p hp) (hw q hq)
  exact ⟨a,Set.mem_insert_of_mem _ ha,h⟩

lemma part_normal {H D : Subgroup (MatG n K)} (hn : NormalIn D H) :
    NormalIn (partGroup D) H := by
  refine ⟨fun _ hx => hn.1 (part_subset D hx),?_⟩
  intro g hg x hx
  refine ⟨_,irr_translate (irr_part D) g g⁻¹,?_,⟨1,one_part D,by simp⟩,⟨x,hx,rfl⟩⟩
  rintro _ ⟨a,ha,rfl⟩
  exact hn.2 g hg _ (part_subset D ha)

lemma finite_of_discrete (D : Subgroup (MatG n K)) (h : partGroup D = ⊥) : Finite D := by
  have aux (I : Ideal (Reg n K)) : ∀ S : Set (MatG n K), S ⊆ D → van S = I → S.Finite := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro S hs e
      subst I
      by_cases hi : Irr S
      · apply Set.Subsingleton.finite
        intro x hx y hy
        have hm : x⁻¹ * y ∈ partGroup D := by
          refine ⟨_,irr_translate hi x⁻¹ 1,?_,⟨x,hx,by simp⟩,⟨y,hy,mul_one _⟩⟩
          rintro _ ⟨z,hz,rfl⟩
          exact D.mul_mem (D.mul_mem (D.inv_mem (hs hx)) (hs hz)) D.one_mem
        rw [h,Subgroup.mem_bot,inv_mul_eq_one] at hm
        exact hm
      have cut (p : Reg n K) (hp : ∃ x ∈ S, eval (entriesInv x) p ≠ 0) :
          {x ∈ S | eval (entriesInv x) p = 0}.Finite := by
        refine ih (van {x ∈ S | eval (entriesInv x) p = 0}) ?_ _ (fun _ hx => hs hx.1) rfl
        refine lt_of_le_of_ne (fun q hq => mem_van.mpr fun x hx => mem_van.mp hq x hx.1) ?_
        obtain ⟨x,hx,hn⟩ := hp
        intro e
        apply hn
        apply mem_van.mp _ x hx
        rw [e]
        exact mem_van.mpr fun _ hh => hh.2
      unfold Irr at hi
      push Not at hi
      obtain ⟨p,q,hp,hq,hpq⟩ := hi
      apply ((cut p hp).union (cut q hq)).subset
      intro x hx
      by_cases he : eval (entriesInv x) p = 0
      · exact Or.inl ⟨hx,he⟩
      exact Or.inr ⟨hx,hpq x hx he⟩
  exact Set.finite_coe_iff.mpr (aux _ D (Set.Subset.refl _) rfl)

theorem finite_unipotent (H U : Subgroup (MatG n K)) (hr : GeomReductive H)
    (hc : ZClosed U) (hn : NormalIn U H) (hu : AllUnipotent U) : Finite U :=
  finite_of_discrete U (hr.2.2 (partGroup U) (part_closed U hc) (irr_part U) (part_normal hn)
    (fun x hx => hu x (part_subset U hx)))

end PI.SS
end

end SSRad

section SSBlock

/-! The simple factors of the tautological representation give a
simultaneous regular homomorphism to a product of general linear groups.
For a geometrically reductive group the joint kernel is finite. -/
noncomputable section
namespace PI.SS
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

def standard (H : Subgroup (MatG n K)) : H →* Module.End K (Fin n → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp H.subtype)

lemma linear_matrix_eval (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (ℓ : (Fin n → K) →ₗ[K] K) :
    ℓ (A.mulVec v) = ∑ i, (∑ j, A i j * v j) * ℓ (Pi.single i 1) := by
  let x := A.mulVec v
  have hx : x = ∑ i, x i • Pi.single i (1 : K) := by
    funext j
    simp [Pi.single_apply]
  change ℓ x = _
  rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

lemma standard_regular (H : Subgroup (MatG n K)) :
    Regular (fun h : H => coord h.val) (standard H) := by
  intro v ℓ
  let p (b : Bool) : Reg n K :=
    ∑ i, (∑ j, X (b, i, j) * C (v j)) * C (ℓ (Pi.single i 1))
  constructor
  · refine ⟨p true, fun h => ?_⟩
    change ℓ (h.val.val.mulVec v) = _
    simp only [linear_matrix_eval, p, map_sum, map_mul, eval_X, eval_C]
    rfl
  · refine ⟨p false, fun h => ?_⟩
    change ℓ ((h.val⁻¹).val.mulVec v) = _
    simp only [linear_matrix_eval, p, map_sum, map_mul, eval_X, eval_C]
    rfl

end PI.SS
end

end SSBlock

import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M02PoincareDescent

/-!
Isolated port part 3/5 (21 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareDescent

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Residue ===
section
/-! # Residue fields for finite embeddings -/


noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open IsLocalRing

abbrev cpRes (p : Nat.Primes) := ResidueField (cpInt p)
abbrev cpRed (p : Nat.Primes) := residue (cpInt p)


lemma cpRed_zero (x : cpInt p) : cpRed p x = 0 ↔ ‖(x : Cp p)‖ < 1 := by
  rw [residue_eq_zero_iff, ← not_iff_not, notMem_maximalIdeal, not_lt]
  constructor
  · rintro ⟨u,rfl⟩
    let y : cpInt p := ↑(u⁻¹)
    calc
      (1:ℝ) = ‖(↑((↑u : cpInt p) * y) : Cp p)‖ := by simp [y]
      _ ≤ _ := by
        change ‖(↑(↑u : cpInt p) : Cp p) * y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : Cp p)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1; rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))

lemma cpRed_eq (x y : cpInt p) : cpRed p x = cpRed p y ↔ ‖(x : Cp p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, cpRed_zero]; rfl

scoped instance cpResChar (p : Nat.Primes) : CharP (cpRes p) p.val := by
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p), cpRed_zero]
  simpa using cp_p_lt p


def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

omit [NumberField K] in
section
lemma mem_padCenter (v : FinEmb K p) (x : 𝓞 K) : x ∈ padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)

lemma cpResEmb_eq (v : FinEmb K p) (x y : 𝓞 K) :
    cpResEmb v x = cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _

end

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_ne (p : Nat.Primes) : padBase p ≠ ⊥ := by simp [padBase, p.prop.ne_zero]


scoped instance (p : Nat.Primes) : (padBase p).IsMaximal := by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h := Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

omit [NumberField K] in
scoped instance (v : FinEmb K p) : (padCenter v).LiesOver (padBase p) :=
  ⟨by ext x; simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]⟩

lemma padCenter_ne (v : FinEmb K p) : padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _

scoped instance (v : FinEmb K p) : (padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)

lemma padCenter_eq {v w : FinEmb K p} : padCenter v = padCenter w ↔ padAV v = padAV w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := weak_single w 1 (by simp) (fun _ => 1) (by simp)
    have hm : y ∈ padCenter w := h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a : cpResEmb w y = cpResEmb w 1 := (cpResEmb_eq ..).mpr (hy w rfl)
    have b : cpResEmb w y = 0 := hm
    simp [a] at b
  · intro h; ext x; rw [mem_padCenter, mem_padCenter]
    exact iff_of_eq (congrArg (fun (u : AbsoluteValue K ℝ) => u x < 1) h)


lemma padCongr_norm {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1) : padAV w = padAV v := by
  rw [← padCenter_eq]; ext x
  have e : cpResEmb w x = cpResEmb v x ^ n := by
    rw [← map_pow, cpResEmb, cpResEmb, RingHom.comp_apply, RingHom.comp_apply, cpRed_eq]
    change ‖w x - v (↑(x ^ n) : K)‖ < 1
    simpa using h x
  change cpResEmb w x = 0 ↔ cpResEmb v x = 0
  simp [e,hn]

lemma padCongr_ext {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1)
    (x : K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x ^ n‖ < 1 := by
  have e := padCongr_norm hn h
  obtain ⟨y,hy,_⟩ := weak_single v x hx (fun _ => 1) (by simp)
  let a : cpInt p := ⟨v x,hx⟩
  let b : cpInt p := ⟨w x, show padAV w x ≤ 1 by rw [e]; exact hx⟩
  have h₁ := (cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂ := (cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a^n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow, cpRed_eq]
  exact h y

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Residue ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Trace ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

abbrev Index (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Determinant of the pairing between integral basis and any test tuple. -/
lemma cross (y : Index K → K) :
    (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)).det =
      discr K * ((integralBasis K).toMatrix y).det := by
  rw [coe_discr, Algebra.discr, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Algebra.traceMatrix_apply, Basis.toMatrix_apply]
  conv => lhs; rw [← (integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma coord_int_le (p : Nat.Primes) (x : 𝓞 K) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  change ‖((integralBasis K).repr (algebraMap _ _ x) i : Cp p)‖ ≤ 1
  rw [integralBasis_repr_apply, eq_intCast, Rat.cast_intCast]
  exact cp_norm_int_le_one ..


lemma coord_le {x : K} (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  obtain ⟨z,hz,h⟩ := clear_p _ hx
  have h' : ‖((integralBasis K).repr (z * x) i : Cp p)‖ ≤ 1 := coord_int_le p ⟨_,h⟩ i
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Rat.cast_mul,
    Rat.cast_intCast, norm_mul, hz, one_mul] at h'
  exact h'

lemma det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ)
    (h : ∀ i j, ‖(M i j : Cp p)‖ ≤ 1) : ‖(M.det : Cp p)‖ ≤ 1 := by
  let N := Matrix.of fun i j => (⟨_,h i j⟩ : cpInt p)
  change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
  rw [RingHom.map_det]
  change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
  rw [← RingHom.map_det]
  exact N.det.prop

def IsDual (p : Nat.Primes) (y : K) : Prop :=
  ∀ x : 𝓞 K, ‖(Algebra.trace ℚ K (x * y) : Cp p)‖ ≤ 1


lemma dual_norm {y : K} (h : IsDual p y) :
    ‖(discr K : Cp p)‖ * ‖(Algebra.norm ℚ y : Cp p)‖ ≤ 1 := by
  let b := integralBasis K
  let z i := y * b i
  have hm : b.toMatrix z = Algebra.leftMulMatrix b y := by
    ext; rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
  rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul, Algebra.norm_eq_matrix_det b,
    ← hm, ← cross]
  apply det_le
  intro i j
  rw [Matrix.of_apply, Algebra.traceForm_apply, show integralBasis K i * z j = b i * b j * y by
      dsimp [z,b]; ring]
  simp only [b, integralBasis_apply]
  exact h (RingOfIntegers.basis K i * RingOfIntegers.basis K j)

lemma basis_dual (p : Nat.Primes) (i : Index K) :
    IsDual p ((integralBasis K).traceDual i) := by
  intro x
  rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual]
  exact coord_int_le ..

lemma discr_lb (p : Nat.Primes) (a : ℚ)
    (h : ∀ y : K, IsDual p y → ∀ v : FinEmb K p, ‖v (a • y)‖ ≤ 1) :
    ‖(a : Cp p)‖ ^ finrank ℚ K ≤ ‖(discr K : Cp p)‖ := by
  let b := integralBasis K
  let y i := a • b.traceDual i
  have e := cross y
  have mat : (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)) = a • 1 := by
    ext
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    unfold y b
    rw [map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
  rw [mat, Matrix.det_smul, Matrix.det_one, mul_one, ← finrank_eq_card_basis b] at e
  rw [← norm_pow, ← Rat.cast_pow, e, Rat.cast_mul, Rat.cast_intCast, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact det_le _ fun i j => coord_le (h _ (basis_dual p j)) i

end PadTrace

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Trace ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.World ===
section
/-!
# Domain of summation and descent
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {K L : Amb} {α : Type*}

@[simp] lemma v_wact (w : World) (g : AutC) (x) : (wact w g).v x = w.v (g x) := by
  cases w <;> rfl

lemma wact_mul (w : World) (g h : AutC) :
    wact w (g*h) = wact (wact w g) h := by cases w <;> rfl

@[simp] lemma wact_one (w : World) : wact w 1 = w := by cases w <;> rfl

lemma place_surjective (K : Amb) [NumberField K] : Function.Surjective (place K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  rintro (v|⟨p,v⟩)
  · obtain ⟨e,he⟩ := extend_pair K.val.toRingHom v
    exact ⟨.inf e, congrArg Place.arch (RingHom.ext he)⟩
  · obtain ⟨e,he⟩ := extend_pair_Cp K.val.toRingHom v
    exact ⟨.fin e, congrArg (fun u => Place.fin ⟨p,u⟩) (RingHom.ext he)⟩

lemma place_abs (w : World) (x : K) :
    (place K w).abs x = w.v x := by cases w <;> rfl

lemma restrict_place (h : K ≤ L) (w : World) :
    restrictPlace (IntermediateField.inclusion h).toRingHom (place L w) = place K w := by
  cases w <;> rfl

lemma place_wact (w : World) (g : AutC) :
    place K (wact w g) = restrictPlace (K.equivMap g.toRingHom.toRatAlgHom).toRingHom
      (place (K.map g.toRingHom.toRatAlgHom) w) := by
  cases w <;> rfl

lemma place_eq_iff {w w'} :
    place K w = place K w' ↔ ∃ g, Fixes g K ∧ w = wact w' g := by
  constructor
  · cases w <;> cases w'
    · rename_i e e'
      intro h
      have h' := Place.arch.inj h
      refine ⟨e.trans e'.symm, fun x hx => ?_, congrArg Conjectures.Bsd.ShaAvCoarseV1.World.inf (RingEquiv.ext fun x => by simp)⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun h' ⟨x,hx⟩)
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rename_i p e q e'
      intro h
      have h' := Sigma.mk.inj (Place.fin.inj h)
      rcases h' with ⟨rfl, h''⟩
      refine ⟨e.trans e'.symm, fun x hx => ?_, congrArg Conjectures.Bsd.ShaAvCoarseV1.World.fin (RingEquiv.ext fun x => by simp)⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun (eq_of_heq h'') ⟨x,hx⟩)
  · rintro ⟨g,hg,rfl⟩
    cases w' with
    | inf e => exact congrArg Place.arch (RingHom.ext fun x => congrArg e (hg _ x.property))
    | @fin p e =>
      exact congrArg (fun v => Place.fin ⟨p,v⟩) (RingHom.ext fun x => congrArg e (hg _ x.property))

lemma over_iff {f : World → α} :
    Over K f ↔ ∀ w g, Fixes g K → f (wact w g) = f w := by
  refine ⟨fun h w g hg => h (place_eq_iff.mpr ⟨g,hg,rfl⟩), fun h w w' hww' => ?_⟩
  obtain ⟨g,hg,rfl⟩ := place_eq_iff.mp hww'
  exact h _ _ hg

lemma over_place (f : Place K → α) : Over K (fun w => f (place K w)) :=
  fun _ _ h => congrArg f h

lemma Over.mono {f : World → α} (hf : Over K f) (h : K ≤ L) : Over L f :=
  over_iff.mpr fun w g hg => over_iff.mp hf w g (hg.mono h)

/-- Predicate transport between cofinite places and cofinite primes. -/
lemma cofinite_place_iff [NumberField K] {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, P (place K (.fin e)) := by
  rw [cofinite_place, cofinite_finPlace]
  apply eventually_congr (Eventually.of_forall _)
  intro p
  refine ⟨fun h e => h _, fun h v => ?_⟩
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨e,he⟩ := extend_pair_Cp K.val.toRingHom v
  have hv : e.toRingHom.comp K.val.toRingHom = v := RingHom.ext he
  rw [← hv]
  exact h e

def liftWorld [NumberField K] (v : Place K) : World :=
  (place_surjective K v).choose

@[simp] lemma place_liftWorld [NumberField K] (v : Place K) :
    place K (liftWorld v) = v := (place_surjective K v).choose_spec

lemma Over.lift_place [NumberField K] {f : World → α} (hf : Over K f) (w) :
    f (liftWorld (place K w)) = f w := hf (place_liftWorld _)

namespace WFinite

lemma place [NumberField K] {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    WFinite (fun w => f (place K w)) :=
  ⟨⟨K,inferInstance,over_place f⟩, cofinite_place_iff.mp hf⟩

variable {f g : World → ℝ}

lemma lift_cofinite (hf : WFinite f) [NumberField K] (hK : Over K f) :
    ∀ᶠ v : Place K in cofinite, f (liftWorld v) = 0 := by
  rw [cofinite_place_iff]
  simp_rw [hK.lift_place]
  exact hf.fin

lemma wact (hf : WFinite f) (e : AutC) : WFinite (fun w => f (wact w e)) := by
  obtain ⟨K,_,hK⟩ := hf.field
  refine ⟨⟨K.map e.toRingHom.toRatAlgHom,inferInstance,fun w w' h => hK ?_⟩,
    hf.fin.mono fun _ h _ => h _⟩
  exact (place_wact (K := K) w e).trans ((congrArg _ h).trans (place_wact (K := K) w' e).symm)

lemma congr (hf : WFinite f) (h : ∀ w, f w = g w) : WFinite g := funext h ▸ hf

lemma zero : WFinite (fun _ => 0) :=
  ⟨⟨⊥,inferInstance,fun _ _ _ => rfl⟩, Eventually.of_forall fun _ _ => rfl⟩

lemma field₂ (hf : WFinite f) (hg : WFinite g) :
    ∃ K : Amb, NumberField K ∧ Over K f ∧ Over K g := by
  obtain ⟨K,_,hK⟩ := hf.field
  obtain ⟨L,_,hL⟩ := hg.field
  exact ⟨K ⊔ L,inferInstance,Over.mono hK le_sup_left,Over.mono hL le_sup_right⟩

lemma map₂ (hf : WFinite f) (hg : WFinite g) (op : ℝ → ℝ → ℝ) (h : op 0 0 = 0) :
    WFinite (fun w => op (f w) (g w)) := by
  obtain ⟨K,_,hf',hg'⟩ := hf.field₂ hg
  refine ⟨⟨K,inferInstance,fun _ _ h => congrArg₂ op (hf' h) (hg' h)⟩,?_⟩
  filter_upwards [hf.fin,hg.fin] with p hf hg e
  rw [hf,hg,h]

lemma add (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w + g w) :=
  hf.map₂ hg (· + ·) (by simp)

lemma sub (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w - g w) :=
  hf.map₂ hg (· - ·) (by simp)

lemma max (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w ⊔ g w) :=
  hf.map₂ hg (· ⊔ ·) (by simp)

lemma min (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w ⊓ g w) :=
  hf.map₂ hg (· ⊓ ·) (by simp)

lemma mul (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w * g w) :=
  hf.map₂ hg (· * ·) (by simp)

lemma neg (hf : WFinite f) : WFinite (fun w => -f w) :=
  hf.map₂ hf (fun x _ => -x) (by simp)

lemma const_mul (hf : WFinite f) (a : ℝ) : WFinite (fun w => a * f w) :=
  hf.map₂ hf (fun x _ => a*x) (by simp)

lemma mul_const (hf : WFinite f) (a : ℝ) : WFinite (fun w => f w * a) :=
  hf.map₂ hf (fun x _ => x*a) (by simp)

lemma sum {ι : Type*} {f : ι → World → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, WFinite (f i)) :
    WFinite (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    exact hf.1.add (ih hf.2)

end WFinite

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Green.World ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Air ===
section
/-! # Residue action and unramified quotient -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

instance : IsGalois (ZMod p) (kL p) := ⟨⟩

/-- Restriction of a ring map to integral codomain. -/
def OL.restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) : R →+* OL p where
  toFun x := OL.mk (f x) (hf x)
  map_zero' := by apply OL.ext; simp
  map_one' := by apply OL.ext; simp
  map_add' x y := by apply OL.ext; simp
  map_mul' x y := by apply OL.ext; simp

lemma OL.coe_restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) (x : R) :
    (OL.restrict p f hf x : QL p) = f x := OL.coe_mk _ _

def OL.act (g : GLoc p) : OL p →+* OL p :=
  restrict p (g.toAlgHom.toRingHom.comp (algebraMap _ _))
    (fun x => by change ‖g _‖ ≤ 1; rw [norm_gloc]; exact x.bound)

lemma OL.coe_act (g : GLoc p) (x : OL p) : (OL.act p g x : QL p) = g x := OL.coe_mk _ _

private def gust (g : GLoc p) : kL p →+* kL p :=
  (red p).liftOfSurjective (red_surjective p) ⟨(red p).comp (OL.act p g), by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, red_zero_iff, ← OL.norm_coe, OL.coe_act,
      norm_gloc, OL.norm_coe, ← red_zero_iff]
    exact hx⟩

private lemma gust_red (g : GLoc p) (x : OL p) :
    gust p g (red p x) = red p (OL.act p g x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma small_surjective : Surjective (small p) := by
  intro x
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact ⟨x, small_coe p x⟩

private lemma gust_small (g : GLoc p) (x : QL p) :
    gust p g (small p x) = small p (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, small_coe, gust_red, ← OL.coe_act, small_coe]
  rw [small_out p hx, small_out p (by rwa [norm_gloc]), map_zero]

private def galOf (e : kL p ≃+* kL p) : Gal(kL p/ZMod p) :=
  { e with
    commutes' := fun a => by
      change e _ = _
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast] }

def air : GLoc p →* Gal(kL p/ZMod p) where
  toFun g := galOf p
    { gust p g with
      invFun := gust p g⁻¹
      left_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small]
      right_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small] }
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    exact gust_small _ _ _
  map_mul' g h := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    change gust _ _ _ = gust _ _ (gust _ _ _)
    simp [gust_small]

lemma air_red (g : GLoc p) (x : OL p) :
    air p g (red p x) = red p (OL.act p g x) := gust_red p g x

lemma air_small (g : GLoc p) (x : QL p) :
    air p g (small p x) = small p (g x) := gust_small p g x

lemma continuous_air : Continuous (air p) := by
  apply continuous_gal
  intro g x
  obtain ⟨x, rfl⟩ := small_surjective p x
  filter_upwards [eventually_eval _ g x] with h hh
  rw [air_small, air_small, hh]

def drift : Gal(kL p/ZMod p) := galOf p (frobeniusEquiv _ p)

lemma drift_apply (x : kL p) : drift p x = x ^ (p : ℕ) := by rfl

lemma air_eq_one {g : GLoc p} : air p g = 1 ↔ g ∈ inertia p := by
  rw [mem_inertia_iff]
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1) hx).mp
    rw [← air_small, h]; rfl
  · intro h
    ext x
    obtain ⟨x, rfl⟩ := red_surjective p x
    rw [air_red, AlgEquiv.one_apply, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act]
    exact h _ x.bound

lemma inertia_ker : inertia p = (air p).ker := Subgroup.ext fun _ => (air_eq_one p).symm

lemma air_eq_drift {g : GLoc p} : air p g = drift p ↔ Froben p g := by
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx : ‖x ^ (p : ℕ)‖ ≤ 1)).mp
    rw [← air_small, h, drift_apply, small_pow]
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := red_surjective p x
    rw [air_red, drift_apply, ← map_pow, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act, map_pow]
    exact h _ x.bound

lemma small_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : QL p) :
    small p (g x) = small p x := by
  rw [← air_small, (air_eq_one p).mpr hg]; rfl

lemma Froben.small_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (x : QL p) :
    small p (f x) = small p x ^ (p : ℕ) := by
  rw [← air_small, (air_eq_drift p).mpr hf, drift_apply]

section roots
variable {n : ℕ}

lemma norm_of_root (hn : n ≠ 0) {x : QL p} (hx : x ^ n = 1) : ‖x‖ = 1 :=
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp (by rw [← norm_pow, hx, norm_one, one_pow])

lemma root_small_one {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = 1) : x = 1 := by
  let a := OL.mk x ((small_ne_zero p).mp (h ▸ one_ne_zero)).le
  have ha : red p a = 1 := by rw [← small_coe, OL.coe_mk, h]
  have hm : a ^ n = 1 := by apply OL.ext; simpa [a] using hx
  have he := geom_sum_mul a n
  rw [hm, sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h1
  · have hh : (n : kL p) = 0 := by simpa [ha] using congrArg (red p) h0
    exact (hn ((CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hh)).elim
  · simpa [a] using congrArg (algebraMap (OL p) (QL p)) (sub_eq_zero.mp h1)

lemma eq_root {x y : QL p} (hx : x ^ n = 1) (hy : y ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = small p y) : x = y := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have uy := norm_of_root p hn' hy
  have y0 : y ≠ 0 := by intro e; simp [e] at uy
  rw [← div_eq_one_iff_eq y0, div_eq_mul_inv]
  refine root_small_one p (by rw [mul_pow, hx, inv_pow, hy]; simp) hn ?_
  rw [small_mul p (norm_of_root p hn' hx).le (by simp [uy]), small_inv, h,
    mul_inv_cancel₀ ((small_ne_zero p).mpr uy)]

lemma primitive_small {x : QL p} (hx : IsPrimitiveRoot x n) (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p x) n where
  pow_eq_one := by rw [← small_pow, hx.pow_eq_one, small_one]
  dvd_of_pow_eq_one i hi := hx.dvd_of_pow_eq_one i (root_small_one p
    (by rw [pow_right_comm, hx.pow_eq_one, one_pow]) hn (by rwa [small_pow]))

lemma inertia_root {g : GLoc p} (hg : g ∈ inertia p) {x : QL p}
    (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : g x = x :=
  eq_root p (by rw [← map_pow,hx,map_one]) hx hn (small_inertia p hg x)

lemma Froben.root_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f)
    {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : f x = x ^ (p : ℕ) :=
  eq_root p (by rw [← map_pow,hx,map_one])
    (by rw [pow_right_comm,hx,one_pow]) hn (by rw [hf.small_action,small_pow])

lemma lift_root {a : kL p} (ha : a ^ n = 1) (hn : ¬(p : ℕ) ∣ n) :
    ∃ x, small p x = a ∧ x ^ n = 1 := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  have hz := via_primitive p (NeZero.ne n)
  obtain ⟨i,_,rfl⟩ := (primitive_small p hz hn).eq_pow_of_pow_eq_one ha
  exact ⟨via p (zeta n) ^ i, small_pow .., by rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩

end roots

section gal
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma finite_gal_range (x : L) : (Set.range fun g : Gal(L/K) => g x).Finite := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  exact (isCompact_range (locally_eval K x).continuous).finite_of_discrete

lemma gal_period (g : Gal(L/K)) (x : L) : ∃ d : ℕ, 0 < d ∧ (g ^ d) x = x := by
  have := (finite_gal_range K x).to_subtype
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Set.rangeFactorization (fun g : Gal(L/K) => g x) (g^i))
  replace e : (g ^ a) x = (g ^ b) x := congrArg Subtype.val e
  wlog h : a < b generalizing a b
  · exact this b a (Ne.symm ne) e.symm (by omega)
  refine ⟨b-a, by omega, (g ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le h.le, e]

lemma whole_of_fixed (H : Subgroup Gal(L/K)) (hc : IsClosed (H : Set Gal(L/K)))
    (h : ∀ x : L, (∀ g ∈ H, g x = x) → ∃ k, algebraMap K L k = x) : H = ⊤ := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H,hc⟩ : ClosedSubgroup Gal(L/K))
  change (IntermediateField.fixedField H).fixingSubgroup = H at e
  have hf : IntermediateField.fixedField H = ⊥ :=
    bot_unique fun x hx => IntermediateField.mem_bot.mpr (h x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [hf, IntermediateField.fixingSubgroup_bot] at e
  exact e.symm

end gal

lemma drift_pow (n : ℕ) (x : kL p) : (drift p ^ n) x = x ^ (p : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, drift_apply, pow_succ (p : ℕ), pow_mul]

lemma tame_degree {d : ℕ} (hd : 0 < d) : ¬(p : ℕ) ∣ (p : ℕ)^d - 1 := by
  intro h
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  have := Nat.dvd_sub (dvd_pow_self _ hd.ne') h
  rw [Nat.sub_sub_self hpos.le] at this
  exact p.2.not_dvd_one this

lemma residue_torsion {a : kL p} (ha : a ≠ 0) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ a ^ n = 1 := by
  obtain ⟨d,hd,e⟩ := gal_period _ (drift p) a
  rw [drift_pow] at e
  refine ⟨_, tame_degree p hd, mul_right_cancel₀ ha ?_⟩
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  rw [← pow_succ, Nat.sub_add_cancel hpos.le, e, one_mul]

lemma gloc_fixed {x : QL p} (h : ∀ g : GLoc p, g x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)

lemma gloc_fixed_int {x : QL p} (h : ∀ g : GLoc p, g x = x) (hx : ‖x‖ ≤ 1) :
    ∃ y, algebraMap ℤ_[p] (QL p) y = x := by
  obtain ⟨y,rfl⟩ := gloc_fixed p h
  rw [norm_ratQL] at hx
  exact ⟨⟨y,hx⟩, IsScalarTower.algebraMap_apply _ ℚ_[p] _ _⟩

lemma surjective_air : Surjective (air p) := by
  rw [← MonoidHom.range_eq_top]
  refine whole_of_fixed _ _ (isCompact_range (continuous_air p)).isClosed ?_
  intro a h
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, map_zero _⟩
  obtain ⟨n,hn,he⟩ := residue_torsion p ha
  obtain ⟨x,rfl,hx⟩ := lift_root p he hn
  have hx' : ‖x‖ = 1 := (small_ne_zero p).mp ha
  obtain ⟨y,rfl⟩ := gloc_fixed_int p (fun g => eq_root p (by rw [← map_pow,hx,map_one]) hx hn
    (by rw [← air_small]; exact h _ ⟨g,rfl⟩)) hx'.le
  exact ⟨_, (small_int p y).symm⟩

lemma exists_froben : ∃ f, Froben p f := by
  obtain ⟨f,h⟩ := surjective_air p (drift p)
  exact ⟨f, (air_eq_drift p).mp h⟩

lemma drift_generates (H : Subgroup Gal(kL p/ZMod p))
    (hc : IsClosed (H : Set Gal(kL p/ZMod p))) (hf : drift p ∈ H) : H = ⊤ := by
  refine whole_of_fixed _ _ hc ?_
  intro a h
  have ha : a ∈ (⊥ : Subfield (kL p)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ((drift_apply p _).symm.trans (h _ hf))
  exact (show (⊥ : Subfield (kL p)) ≤ (algebraMap (ZMod p) (kL p)).fieldRange from bot_le) ha

theorem Froben.generates {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (H : Subgroup (GLoc p))
    (hc : IsClosed (H : Set (GLoc p))) (hi : inertia p ≤ H) (h : f ∈ H) : H = ⊤ := by
  have hall := drift_generates p (H.map (air p)) (hc.isCompact.image (continuous_air p)).isClosed
    ⟨f,h,(air_eq_drift p).mpr hf⟩
  apply top_unique
  intro g _
  obtain ⟨v,hv,e⟩ := show air p g ∈ H.map (air p) by rw [hall]; trivial
  have hgv : g*v⁻¹ ∈ inertia p := (air_eq_one p).mp (by rw [map_mul, map_inv,e,mul_inv_cancel])
  simpa using H.mul_mem (hi hgv) hv

lemma Froben.fixed {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) {x : QL p}
    (hi : ∀ g ∈ inertia p, g x = x) (h : f x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x := by
  have he := hf.generates (MulAction.stabilizer (GLoc p) x)
    (isClosed_eq (locally_eval _ x).continuous continuous_const) (fun g hg => hi g hg) h
  exact gloc_fixed p fun g => show g ∈ MulAction.stabilizer (GLoc p) x by rw [he]; trivial
end OAI.NumberTheory.RankCircuits.XL.North
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Air ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Standard ===
section
/-!
# Standard projective embeddings of abelian varieties

This lightweight interface records the addition and multiplication polynomials
we use, including their descent and the scalar identities expressing compatibility
of the underlying rigidified line bundle isomorphisms.

The construction (`ShaAV.Line.StandardProof`) proves `AV.Standard` whenever the
embedding is full with symmetric O(1), using the theorem of the cube.
-/

noncomputable section

namespace SAV.AV
open OAI.NumberTheory.ShaFiniteness

variable (X : AV)

/-- Witness data; see `Standard`. -/
structure LawData where
  normer : ℤ → X → ℂ
  para : X → X → ℂ
  mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ
  addPoly : X.ι → X.ι → MvPolynomial (X.prod X).ι ℂ

/-- Properties of the chosen multiplication and addition laws. -/
structure LawData.Valid (D : LawData X) : Prop where
  normer_ne_zero (n x) : D.normer n x ≠ 0
  normer_zero (n) : D.normer n 0 = 1
  para_ne_zero (x y) : D.para x y ≠ 0
  para_zero_right (x) : D.para x 0 = 1
  para_zero_left (y) : D.para 0 y = D.normer (-1) y
  para_self (x) : D.para x x = D.normer 2 x
  normer_mul (m n : ℤ) (x) :
    D.normer (m * n) x = D.normer m (n • x) * D.normer n x ^ (m.natAbs ^ 2)
  para_zsmul (n : ℤ) (x y) :
    D.para (n • x) (n • y) * D.normer n x ^ 2 * D.normer n y ^ 2 =
      D.para x y ^ (n.natAbs ^ 2) * D.normer n (x + y) * D.normer n (x - y)
  mulPoly_homogeneous (n i) : (D.mulPoly n i).IsHomogeneous (n.natAbs ^ 2)
  mulPoly_eval (n x i) :
    (D.mulPoly n i).eval (X.coord x) = D.normer n x * X.coord (n • x) i
  addPoly_homogeneous (i j) : (D.addPoly i j).IsHomogeneous 2
  addPoly_eval (x y i j) :
    (D.addPoly i j).eval ((X.prod X).coord (x, y)) =
      D.para x y * X.coord (x + y) i * X.coord (x - y) j
  normer_act (g : AutC) (hg : X.Stable g) (n x) :
    D.normer n (X.act g x) = g (D.normer n x)
  para_act (g : AutC) (hg : X.Stable g) (x y) :
    D.para (X.act g x) (X.act g y) = g (D.para x y)
  mulPoly_map (g : AutC) (hg : X.Stable g) (n i) :
    (D.mulPoly n i).map g.toRingHom = D.mulPoly n i
  addPoly_map (g : AutC) (hg : X.Stable g) (i j) :
    (D.addPoly i j).map g.toRingHom = D.addPoly i j

/-- The projective section ring is saturated in all nonnegative degrees, and
we have rigidified multiplication and addition laws over fields of definition.
In particular O(1) is symmetric. -/
class Standard : Prop where
  full : X.Full
  exists_laws : ∃ D : LawData X, D.Valid X

private def _toGAV (X : AV) : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV :=
  { toPV := { pts := X.pts, ι := X.ι, fin := X.fin, ord := X.ord,
              coord := X.coord, coord_injective := X.coord_injective,
              normalized := X.normalized, cut := X.cut }
    add := X.add, irred := X.irred, reg_add := X.reg_add, reg_neg := X.reg_neg }

private def laws : LawData X :=
  let D := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.laws (_toGAV X)
  ⟨D.normer, D.para, D.mulPoly, D.addPoly⟩

/-- Scalar in O_x(n²) / O_{nx}(1), normalized to 1 at 0.
Multiplying coordinates of nx by this gives forms in x. -/
def normer : ℤ → X → ℂ := (laws X).normer

/-- Scalar in O_x(2) O_y(2) / (O_{x+y}(1) O_{x-y}(1)), normalized to 1 at (0,0).
Multiplying products of coordinates of x+y, x-y by this gives forms in (x,y). -/
def para : X → X → ℂ := (laws X).para

/-- Multiplication polynomials, degree n². -/
def mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ := (laws X).mulPoly

/-- Duplication polynomials. -/
def dup : X.ι → MvPolynomial X.ι ℂ := X.mulPoly 2

/-- Addition polynomials for (x+y,x-y), degree 2 on Segre coordinates.
First index for output x+y, second for x-y. -/
def addPoly : X.ι → X.ι → MvPolynomial (X.prod X).ι ℂ := (laws X).addPoly

variable [X.Standard]

theorem full : X.Full := Standard.full

private theorem spec : (laws X).Valid X := by
  have hex : ∃ D : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.LawData (_toGAV X),
      D.Valid (_toGAV X) := by
    obtain ⟨D, hD⟩ := Standard.exists_laws (X := X)
    exact ⟨⟨D.normer, D.para, D.mulPoly, D.addPoly⟩,
      ⟨hD.normer_ne_zero, hD.normer_zero, hD.para_ne_zero, hD.para_zero_right,
       hD.para_zero_left, hD.para_self, hD.normer_mul, hD.para_zsmul,
       hD.mulPoly_homogeneous, hD.mulPoly_eval, hD.addPoly_homogeneous,
       hD.addPoly_eval,
       fun g hg => hD.normer_act g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
       fun g hg => hD.para_act g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
       fun g hg => hD.mulPoly_map g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
       fun g hg => hD.addPoly_map g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩⟩⟩
  have hD := Classical.epsilon_spec hex
  exact ⟨hD.normer_ne_zero, hD.normer_zero, hD.para_ne_zero, hD.para_zero_right,
    hD.para_zero_left, hD.para_self, hD.normer_mul, hD.para_zsmul,
    hD.mulPoly_homogeneous, hD.mulPoly_eval, hD.addPoly_homogeneous,
    hD.addPoly_eval,
    fun g hg => hD.normer_act g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
    fun g hg => hD.para_act g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
    fun g hg => hD.mulPoly_map g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
    fun g hg => hD.addPoly_map g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩⟩

@[simp]
theorem normer_ne_zero (n : ℤ) (x : X) : X.normer n x ≠ 0 :=
  (spec X).normer_ne_zero n x

@[simp]
theorem normer_zero (n : ℤ) : X.normer n 0 = 1 :=
  (spec X).normer_zero n

@[simp]
theorem para_ne_zero (x y : X) : X.para x y ≠ 0 :=
  (spec X).para_ne_zero x y

@[simp]
theorem para_zero_right (x : X) : X.para x 0 = 1 :=
  (spec X).para_zero_right x

theorem para_zero_zero : X.para 0 0 = 1 :=
  X.para_zero_right _

theorem para_zero_left (y : X) : X.para 0 y = X.normer (-1) y :=
  (spec X).para_zero_left y

theorem para_self (x : X) : X.para x x = X.normer 2 x :=
  (spec X).para_self x

theorem normer_mul (m n : ℤ) (x : X) :
    X.normer (m * n) x = X.normer m (n • x) * X.normer n x ^ (m.natAbs ^ 2) :=
  (spec X).normer_mul m n x

theorem para_zsmul (n : ℤ) (x y : X) :
    X.para (n • x) (n • y) * X.normer n x ^ 2 * X.normer n y ^ 2 =
      X.para x y ^ (n.natAbs ^ 2) * X.normer n (x + y) * X.normer n (x - y) :=
  (spec X).para_zsmul n x y

theorem mulPoly_homogeneous (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).IsHomogeneous (n.natAbs ^ 2) :=
  (spec X).mulPoly_homogeneous n i

theorem mulPoly_eval (n : ℤ) (x : X) (i : X.ι) :
    (X.mulPoly n i).eval (X.coord x) = X.normer n x * X.coord (n • x) i :=
  (spec X).mulPoly_eval n x i

theorem dup_homogeneous (i : X.ι) : (X.dup i).IsHomogeneous 4 :=
  X.mulPoly_homogeneous 2 i

theorem dup_eval (x : X) (i : X.ι) :
    (X.dup i).eval (X.coord x) = X.normer 2 x * X.coord ((2 : ℕ) • x) i := by
  simpa only [dup, two_smul] using X.mulPoly_eval 2 x i

theorem addPoly_homogeneous (i j : X.ι) :
    (X.addPoly i j).IsHomogeneous 2 :=
  (spec X).addPoly_homogeneous i j

theorem addPoly_eval (x y : X) (i j : X.ι) :
    (X.addPoly i j).eval ((X.prod X).coord (x, y)) =
      X.para x y * X.coord (x + y) i * X.coord (x - y) j :=
  (spec X).addPoly_eval x y i j

private theorem form_of_poly (Y : PV) {d : ℕ} {f : Y → ℂ} {p : MvPolynomial Y.ι ℂ}
    (hp : p.IsHomogeneous d) (hf : ∀ y, p.eval (Y.coord y) = f y) :
    f ∈ Y.forms d := by
  refine ⟨p, hp, funext fun y => ?_⟩
  change MvPolynomial.aeval (Y.coord y) p = _
  simpa only [MvPolynomial.aeval_eq_eval] using hf y

theorem normer_mem (n : ℤ) (i : X.ι) :
    (fun x => X.normer n x * X.coord (n • x) i) ∈ X.forms (n.natAbs ^ 2) :=
  form_of_poly X (X.mulPoly_homogeneous n i) (fun x => X.mulPoly_eval n x i)

theorem para_mem (i j : X.ι) :
    (fun p : X.prod X =>
      X.para p.1 p.2 * X.coord (p.1 + p.2) i * X.coord (p.1 - p.2) j)
      ∈ (X.prod X).forms 2 :=
  form_of_poly _ (X.addPoly_homogeneous i j) (fun p => X.addPoly_eval p.1 p.2 i j)

variable {X} {g : AutC}

theorem Stable.normer_act (hg : X.Stable g) (n : ℤ) (x : X) :
    X.normer n (X.act g x) = g (X.normer n x) :=
  (spec X).normer_act g hg n x

theorem Stable.para_act (hg : X.Stable g) (x y : X) :
    X.para (X.act g x) (X.act g y) = g (X.para x y) :=
  (spec X).para_act g hg x y

theorem Stable.mulPoly_map (hg : X.Stable g) (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).map g.toRingHom = X.mulPoly n i :=
  (spec X).mulPoly_map g hg n i

theorem Stable.dup_map (hg : X.Stable g) (i : X.ι) :
    (X.dup i).map g.toRingHom = X.dup i :=
  hg.mulPoly_map 2 i

theorem Stable.addPoly_map (hg : X.Stable g) (i j : X.ι) :
    (X.addPoly i j).map g.toRingHom = X.addPoly i j :=
  (spec X).addPoly_map g hg i j

variable {F : Amb} {x y : X}

theorem Defined.normer_mem (h : X.Defined F) (n : ℤ) (hx : X.Rat F x) :
    X.normer n x ∈ F :=
  mem_iff_fixed.mpr fun _ hg => by rw [← (h hg).normer_act, hx.act hg]

theorem Defined.para_mem (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.para x y ∈ F :=
  mem_iff_fixed.mpr fun _ hg => by rw [← (h hg).para_act, hx.act hg, hy.act hg]

theorem Defined.mulPoly_coeff_mem (h : X.Defined F) (n : ℤ) (i : X.ι) (d) :
    (X.mulPoly n i).coeff d ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← MvPolynomial.coeff_map, (h hg).mulPoly_map]

theorem Defined.dup_coeff_mem (h : X.Defined F) (i : X.ι) (d) :
    (X.dup i).coeff d ∈ F :=
  h.mulPoly_coeff_mem 2 i d

theorem Defined.addPoly_coeff_mem (h : X.Defined F) (i j : X.ι) (d) :
    (X.addPoly i j).coeff d ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← MvPolynomial.coeff_map, (h hg).addPoly_map]

end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Line.Standard ===

-- === BEGIN OAI.NumberTheory.ShaAV.Projectivize.Interface ===
section
/-!
# Interface to the projectivization lemma

We transfer from arbitrary abelian varieties to classical projective
coordinates, equivariantly on ℂ-points.
-/


namespace SAV

class HasProjectiveModel : Prop where
  exists_model {k : Type} [Field k] (A : AbVar k) [Algebra k ℂ] :
    ∃ (X : AV) (e : A.Point ℂ ≃+ X), ∀ (σ : ℂ ≃ₐ[k] ℂ) (p : A.Point ℂ),
      X.coord (e (A.map σ.toAlgHom p)) = σ ∘ X.coord (e p)

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Projectivize.Interface ===

-- === BEGIN OAI.NumberTheory.ShaAV.Smooth.Basic ===
section
/-!
# Linear parameters at the identity of an abelian variety

We measure dimension directly by the identity tangent space.
`Params` bundles a linear projection in the canonical affine chart at the identity,
whose differential gives coordinates on the tangent space.
-/

noncomputable section

namespace SAV.AV

variable (X : AV)

/-- Denominator coordinate for the identity chart. -/
def den : X.ι := X.lead 0

/-- Dimension: dimension of the identity tangent space. -/
def g : ℕ := Module.finrank ℂ (X.tangent 0 X.den)

@[simp] theorem coord_zero_den : X.coord 0 X.den = 1 :=
  (X.normalized 0).choose_spec.1

/-- Linear parameters at the identity. -/
structure Params where
  mat : Fin X.g → X.ι → ℂ
  center : ∀ a, ∑ j, mat a j * X.coord 0 j = 0
  sep : ∀ v ∈ X.tangent 0 X.den, (∀ a, ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X} (p : X.Params)

/-- Parameter values. Used where denominator coordinate is nonzero. -/
def eval (x : X) (a : Fin X.g) : ℂ :=
  ∑ j, p.mat a j * (X.coord x j / X.coord x X.den)

@[simp] theorem eval_zero : p.eval 0 = 0 := by
  funext a
  simp [eval, p.center]

/-- Parameters regular at a center: denominator nonzero and parameters
separate tangent vectors. -/
def Reg (x : X) : Prop :=
  X.coord x X.den ≠ 0 ∧
    ∀ v ∈ X.tangent x X.den, (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

theorem reg_zero : p.Reg 0 :=
  ⟨by simp, p.sep⟩

/-- Coefficients defined over a subfield. -/
def Defined (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ a j, p.mat a j ∈ F

theorem Defined.mono {p : X.Params} {F K : IntermediateField ℚ ℂ} (h : p.Defined F)
    (hle : F ≤ K) : p.Defined K :=
  fun a j => hle (h a j)

end Params
end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Smooth.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Interfaces ===
section
/-! # Interfaces between finiteness and corollaries -/



namespace SAV

/-- Finiteness, including for finite extensions. -/
class ShaFinite : Prop where
  finite {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] : Finite (A.Sha K)

theorem ShaFinite.theorem1_2 [ShaFinite] : Theorem1_2 :=
  fun k _ _ A => ShaFinite.finite A k

/-- Mordell–Weil finite generation. -/
class MW : Prop where
  fg {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] : Module.Finite ℤ (A.Point K)

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Descent.Interfaces ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.Restrict ===
section
/-!
# Functoriality of restriction

Restriction in cohomology only depends on the field map, not the lift to
algebraic closures. On cocycles we exhibit the coboundary giving the difference,
respecting torsion when the cocycle is torsion.
-/



namespace SAV.AbVar

variable {k : Type} [Field k] (A : AbVar k)
variable {K L M : Type} [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M]

lemma d_apply (P) (σ : GK K) : (A.d K P).val σ = A.act σ P - P := rfl

lemma mkClass_surjective (K : Type) [Field K] [Algebra k K] :
    Function.Surjective (A.mkClass K) :=
  QuotientAddGroup.mk'_surjective _

lemma mkClass_eq_zero (z) : A.mkClass K z = 0 ↔ ∃ P, A.d K P = z :=
  QuotientAddGroup.eq_zero_iff z

lemma resZ_apply (f : Lift k K L) (z) (σ : GK L) :
    (A.resZ f z).val σ = A.map f.top (z.val (f.res σ)) := rfl

lemma resZ_id (z) : A.resZ (Lift.id k K) z = z := by
  apply Subtype.ext; funext σ
  rw [resZ_apply, Lift.res_id]
  exact A.map_id _

lemma resZ_comp (g : Lift k L M) (f : Lift k K L) (z) :
    A.resZ (g.comp f) z = A.resZ g (A.resZ f z) := by
  apply Subtype.ext; funext σ
  rw [resZ_apply, resZ_apply, resZ_apply, Lift.res_comp, ← map_comp]
  rfl

lemma resZ_conjugate (f g : Lift k K L) {τ : GK K}
    (h : ∀ x, f.top (τ x) = g.top x) (z : A.Z K) :
    A.d L (A.map f.top (z.val τ)) = A.resZ g z - A.resZ f z := by
  apply Subtype.ext; funext σ
  have eq1 : f.top.comp (galHom k τ) = g.top := AlgHom.ext h
  have eq2 := congrArg (fun x => A.map f.top (z.val x)) (f.conjugate_res g h σ)
  beta_reduce at eq2
  have eq3 (P) : A.map f.top (A.act τ P) = A.map g.top P := by rw [act, ← map_comp, eq1]
  rw [z.property.2, z.property.2, map_add, map_add, map_act, eq3] at eq2
  rw [d_apply, AddSubgroup.coe_sub, Pi.sub_apply, resZ_apply, resZ_apply,
    sub_eq_sub_iff_add_eq_add, add_comm, eq2, add_comm]

lemma resZ_difference (f g : Lift k K L) (h : f.base = g.base)
    (n : ℕ) (z : A.Z K) (hz : n • z = 0) :
    ∃ P, n • P = 0 ∧ A.d L P = A.resZ f z - A.resZ g z := by
  obtain ⟨τ, hτ⟩ := g.exists_conjugate f h.symm
  refine ⟨_, ?_, A.resZ_conjugate g f hτ z⟩
  have hz' : n • z.val τ = 0 := congrArg (fun x => x.val τ) hz
  rw [← map_nsmul, hz', map_zero]

lemma res_mkClass (f : Lift k K L) (z) :
    A.res f (A.mkClass K z) = A.mkClass L (A.resZ f z) := rfl

lemma res_eq (f g : Lift k K L) (h : f.base = g.base) : A.res f = A.res g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  obtain ⟨P, -, hP⟩ := A.resZ_difference f g h 0 z (zero_smul ..)
  rw [res_mkClass, res_mkClass, ← sub_eq_zero, ← map_sub, mkClass_eq_zero]
  exact ⟨P, hP⟩

lemma res_id (x) : A.res (Lift.id k K) x = x := by
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  rw [res_mkClass, resZ_id]

lemma res_comp (g : Lift k L M) (f : Lift k K L) (x) :
    A.res (g.comp f) x = A.res g (A.res f x) := by
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  rw [res_mkClass, res_mkClass, res_mkClass, resZ_comp]

variable [NumberField K]

lemma mem_Sha_iff (x) :
    x ∈ A.Sha K ↔ ∀ v : Place K, A.res (v.lift k) x = 0 := by
  change A.localization K x = 0 ↔ _
  exact funext_iff

/-- Test the local conditions with any lift of the completion maps.
Vanishing does not depend on the choices. -/
lemma local_eq_zero_iff (z : A.Z K) (v : Place K) (f : Lift k K v.Completion)
    (hf : ∀ x, f.base x = algebraMap K _ x) :
    A.res (v.lift k) (A.mkClass K z) = 0 ↔ ∃ P, A.d v.Completion P = A.resZ f z := by
  rw [← A.res_eq f (v.lift k) (AlgHom.ext hf), res_mkClass, mkClass_eq_zero]

lemma mkClass_mem_Sha_iff (z : A.Z K) :
    A.mkClass K z ∈ A.Sha K ↔
      ∀ v : Place K, ∃ P, A.d v.Completion P = A.resZ (v.lift k) z := by
  simp only [mem_Sha_iff, res_mkClass, mkClass_eq_zero]

end SAV.AbVar
end
-- === END OAI.NumberTheory.ShaAV.Statement.Restrict ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Action ===
section
/-!
# Actions and twists

We use the ambient-field convention of the earlier Sha proof: all
automorphisms of ℂ over a subfield, and local field embeddings by
means of isomorphisms ℂ ≃ ℂ_p. We model twists by modifying the
Galois action on points. Only local solubility at finite places is
required here.

This file concerns an additive group `X` with action by the
automorphisms fixing `F`. We also use general actions in this setting
to state results about fields of definition once for twisted and
untwisted points.

Adapted from `ShaFiniteness.Twist`, `ShaFiniteness.Descent`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*}

/-- Action of automorphisms of ℂ fixing `F`. -/
structure Action (F : Amb) (X : Type*) where
  act : fixer F → X → X
  act_one (x) : act 1 x = x
  act_mul (g h) (x) : act (g*h) x = act g (act h x)

namespace Action

variable (A : Action F X)

/-- Fixed by automorphisms fixing both F and K. -/
def Defined (K : Amb) (x : X) : Prop :=
  ∀ g : fixer F, Fixes g.val K → A.act g x = x

/-- The point has open stabilizer (smoothness in the sense of smooth representations). -/
def Smooth (x : X) : Prop :=
  ∃ K : Amb, NumberField K ∧ A.Defined K x

/-- Orbit over K. -/
def orbit (K : Amb) (x : X) : Set X :=
  {y | ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y}

/-- Field of definition (when smooth), relative to F ⊔ K. -/
def field (K : Amb) (x : X) : Amb :=
  ⨅ (L : Amb) (_ : F ≤ L) (_ : K ≤ L) (_ : A.Defined L x), L

/-- Base change. -/
def rest (h : F ≤ K) : Action K X where
  act g := A.act ⟨g.val, fixer_le.mpr h g.property⟩
  act_one := A.act_one
  act_mul g i := A.act_mul ⟨_, fixer_le.mpr h g.property⟩ ⟨_, fixer_le.mpr h i.property⟩

end Action

/-- Additive group with action. -/
structure GAction (F : Amb) (X : Type*) [AddCommGroup X] extends Action F X where
  act_add (g) (x y) : act g (x + y) = act g x + act g y

variable [AddCommGroup X]

namespace GAction

variable (A : GAction F X)

/-- Base change. -/
def rest (h : F ≤ K) : GAction K X where
  toAction := A.toAction.rest h
  act_add _ := A.act_add _

/-- Action bundled as an additive homomorphism. -/
def actHom (g : fixer F) : X →+ X where
  toFun := A.act g
  map_zero' := add_left_cancel (show A.act g 0 + A.act g 0 = A.act g 0 + 0 by
    rw [← A.act_add, add_zero, add_zero])
  map_add' := A.act_add g

/-- Coboundary. -/
def boundary : X →+ (fixer F → X) where
  toFun x g := A.act g x - x
  map_zero' := funext fun g => by change A.actHom g 0 - 0 = 0; simp
  map_add' x y := funext fun g => by
    change A.act g (x+y) - (x+y) = A.act g x - x + (A.act g y - y)
    rw [A.act_add]
    abel

/-- All functions on the automorphism group modulo coboundaries. -/
abbrev Class := (fixer F → X) ⧸ A.boundary.range

def mkClass : (fixer F → X) →+ A.Class := QuotientAddGroup.mk' _

end GAction

/-- Twisted action, locally soluble at every finite place, with chosen centers. -/
structure Twist (A : GAction F X) extends Action F X where
  act_add_auto (g) (x y) : act g (x+y) = act g x + A.act g y
  smooth_zero : toAction.Smooth 0
  ctr {p : Nat.Primes} : Pad p → X
  cov {p} (e e' : Pad p) (g : fixer F) (h : ∀ z, ‖e' (g.val z)‖ = ‖e z‖) :
    act g (ctr e) = ctr e'
  defined_ctr {p} (e : Pad p) : toAction.Defined (padQ e) (ctr e)

namespace Twist

variable {A : GAction F X} (T : Twist A)

/-- Cocycle. -/
def coc (g : fixer F) : X := T.act g 0

def Killed (m : ℕ) : Prop := ∀ g, m • T.coc g = 0

/-- Class of cocycle modulo coboundaries. -/
def toClass : A.Class := A.mkClass T.coc

/-- Period of twist. -/
def period : ℕ := addOrderOf T.toClass

/-- Every finite set containing a twisted orbit has large cardinality. -/
def Hard (r : ℝ) : Prop :=
  ∀ (x : X) (S : Finset X), (∀ g, T.act g x ∈ S) → r ≤ S.card

end Twist

/-- There are twists of arbitrarily large period. -/
def GAction.Unbounded (A : GAction F X) : Prop :=
  ∀ n : ℕ, ∃ T : Twist A, n ≤ T.period

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Action ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Aff ===
section
/-!
# Comparing chordal and affine distances

At a nonarchimedean world, on an affine patch where the chosen coordinate
is maximal, chordal distance equals the sup norm distance. Elsewhere we
give comparisons costing factors in the coordinate ratios.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X : PV) (w : World)

lemma aff_eq_inv_smul (x : X) (i : X.ι) :
    X.aff x i = (X.coord x i)⁻¹ • X.coord x :=
  funext fun _ => div_eq_inv_mul ..

lemma v_aff (x : X) (i j : X.ι) :
    w.v (X.aff x i j) = w.v (X.coord x j) / w.v (X.coord x i) :=
  map_div₀ ..

lemma sup_aff (x : X) (i : X.ι) :
    w.sup (X.aff x i) = X.size w x / w.v (X.coord x i) := by
  rw [aff_eq_inv_smul, w.sup_smul, map_inv₀, X.sup_coord, div_eq_inv_mul]

lemma peak_iff_sup_aff (x : X) (i : X.ι) :
    X.Peak w x i ↔ w.sup (X.aff x i) = 1 := by
  unfold Peak; rw [X.sup_aff]
  constructor
  · intro h; rw [← h, div_self (by intro h0; linarith [X.size_pos w x])]
  · intro h
    by_cases h0 : w.v (X.coord x i) = 0
    · rw [h0, div_zero] at h; norm_num at h
    · exact ((div_eq_one_iff_eq h0).mp h).symm

lemma wedge_aff (x y : X) (i j : X.ι) :
    w.wedge (X.aff x i) (X.aff y j) =
      X.chord w x y * w.sup (X.aff x i) * w.sup (X.aff y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul, wedge_rep]

variable {x y : X} {i : X.ι}

lemma one_le_sup_aff (hx : X.coord x i ≠ 0) : 1 ≤ w.sup (X.aff x i) := by
  rw [X.sup_aff]; exact (one_le_div (w.v.pos_iff.mpr hx)).mpr (X.le_size w x i)

lemma aff_sub_le (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0) :
    w.sup (X.aff x i - X.aff y i) ≤
      X.chord w x y * w.sup (X.aff x i) * w.sup (X.aff y i) := by
  rw [← wedge_aff]
  exact w.sub_le_wedge (i := i) (div_self hx) (div_self hy)

lemma aff_sub_le_of_bounds {B : ℝ} (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0)
    (hxB : w.sup (X.aff x i) ≤ B) (hyB : w.sup (X.aff y i) ≤ B) :
    w.sup (X.aff x i - X.aff y i) ≤ B ^ 2 * X.chord w x y := by
  have h1 := X.aff_sub_le w hx hy
  have hB : 0 ≤ B := (w.sup_nonneg _).trans hxB
  have h2 : w.sup (X.aff x i) * w.sup (X.aff y i) ≤ B * B :=
    mul_le_mul hxB hyB (w.sup_nonneg _) hB
  calc _ ≤ X.chord w x y * (w.sup (X.aff x i) * w.sup (X.aff y i)) := by linarith
    _ ≤ X.chord w x y * (B * B) := mul_le_mul_of_nonneg_left h2 (X.chord_nonneg w x y)
    _ = _ := by ring

lemma chord_le_aff' (x y : X) (i j : X.ι) :
    X.chord w x y * w.sup (X.aff x i) ≤ w.loss 2 * w.sup (X.aff x i - X.aff y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul]
  exact X.chord_le_sub ..

lemma chord_le_aff (hx : X.coord x i ≠ 0) (y : X) :
    X.chord w x y ≤ w.loss 2 * w.sup (X.aff x i - X.aff y i) := by
  calc X.chord w x y ≤ X.chord w x y * w.sup (X.aff x i) :=
        le_mul_of_one_le_right (X.chord_nonneg w x y) (X.one_le_sup_aff w hx)
    _ ≤ _ := X.chord_le_aff' w x y i i

lemma aff_bound_of_chord {B : ℝ} (hx : X.coord x i ≠ 0) (hxB : w.sup (X.aff x i) ≤ B)
    (h : X.chord w x y < (w.loss 2 * B)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (X.aff y i) ≤ w.loss 2 * B := by
  have hpos : 0 < w.loss 2 := w.loss_pos two_pos
  have hB : 1 ≤ B := (X.one_le_sup_aff w hx).trans hxB
  have h1 := X.coord_le_chord w x y i
  have hle : w.v (X.coord x i) / X.size w x ≤ w.loss 2 * (w.v (X.coord y i) / X.size w y) := by
    rcases le_total (X.chord w x y) (w.v (X.coord y i) / X.size w y) with hm | hm
    · rwa [max_eq_right hm] at h1
    · rw [max_eq_left hm] at h1
      have hB1 : 0 < B := by linarith
      have hmul : w.loss 2 * X.chord w x y < B⁻¹ := by
        have := mul_lt_mul_of_pos_left h hpos
        have hsimp : w.loss 2 * (w.loss 2 * B)⁻¹ = B⁻¹ := by field_simp [hpos.ne', hB1.ne']
        rwa [hsimp] at this
      have hsup : X.size w x / w.v (X.coord x i) ≤ B := by rwa [← X.sup_aff]
      have hvp : 0 < w.v (X.coord x i) := w.v.pos_iff.mpr hx
      have hBin : B⁻¹ ≤ w.v (X.coord x i) / X.size w x := by
        rw [inv_eq_one_div, div_le_div_iff₀ hB1 (X.size_pos w x), one_mul]
        linarith [(div_le_iff₀ hvp).mp hsup]
      linarith
  have hvy_pos : 0 < w.v (X.coord y i) := by
    have : 0 < w.loss 2 * (w.v (X.coord y i) / X.size w y) :=
      (div_pos (w.v.pos_iff.mpr hx) (X.size_pos w x)).trans_le hle
    exact (div_pos_iff_of_pos_right (X.size_pos w y)).mp ((mul_pos_iff_of_pos_left hpos).mp this)
  refine ⟨w.v.pos_iff.mp hvy_pos, ?_⟩
  rw [X.sup_aff, div_le_iff₀ hvy_pos]
  have hsup : X.size w x / w.v (X.coord x i) ≤ B := by rwa [← X.sup_aff]
  have hvp : 0 < w.v (X.coord x i) := w.v.pos_iff.mpr hx
  have hxB' : X.size w x ≤ B * w.v (X.coord x i) := (div_le_iff₀ hvp).mp hsup
  have hle' : w.v (X.coord x i) * X.size w y ≤ w.loss 2 * w.v (X.coord y i) * X.size w x := by
    have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (X.size_pos w x).le (X.size_pos w y).le)
    have hL : w.v (X.coord x i) / X.size w x * (X.size w x * X.size w y) = w.v (X.coord x i) * X.size w y := by
      field_simp [(X.size_pos w x).ne']
    have hR : w.loss 2 * (w.v (X.coord y i) / X.size w y) * (X.size w x * X.size w y) =
        w.loss 2 * w.v (X.coord y i) * X.size w x := by
      field_simp [(X.size_pos w y).ne']
    linarith
  have := mul_le_mul_of_nonneg_right hxB' (mul_nonneg hpos.le hvy_pos.le)
  nlinarith [hvp, X.size_pos w x, X.size_pos w y]

lemma sup_aff_eq_of_chord [Mist.Ultra w.v]
    (h : X.chord w x y < (w.sup (X.aff x i))⁻¹) :
    w.sup (X.aff y i) = w.sup (X.aff x i) := by
  have h' := X.coord_le_chord w y x i
  rw [X.chord_comm] at h'
  have aux (a b : X) (hab : X.chord w a b < (w.sup (X.aff a i))⁻¹) :
      w.sup (X.aff b i) ≤ w.sup (X.aff a i) := by
    have h1 := X.coord_le_chord w a b i
    rw [w.loss_ultra, one_mul] at h1
    have hsup_pos : 0 < w.sup (X.aff a i) := by
      by_contra hn; push_neg at hn
      have h0 : w.sup (X.aff a i) = 0 := le_antisymm hn (w.sup_nonneg _)
      rw [h0, inv_zero] at hab; linarith [X.chord_nonneg w a b]
    have hva_pos : 0 < w.v (X.coord a i) := by
      by_contra hn; push_neg at hn
      have h0 : w.v (X.coord a i) = 0 := le_antisymm hn (w.v.nonneg _)
      rw [X.sup_aff, h0, div_zero] at hsup_pos; exact lt_irrefl 0 hsup_pos
    have heq : (w.sup (X.aff a i))⁻¹ = w.v (X.coord a i) / X.size w a := by
      rw [X.sup_aff, inv_div]
    rw [heq] at hab
    have hm : w.v (X.coord a i) / X.size w a ≤ w.v (X.coord b i) / X.size w b := by
      by_contra hlt; push_neg at hlt
      linarith [max_lt hab hlt]
    have hvb_pos : 0 < w.v (X.coord b i) :=
      (div_pos_iff_of_pos_right (X.size_pos w b)).mp ((div_pos hva_pos (X.size_pos w a)).trans_le hm)
    rw [X.sup_aff, X.sup_aff]
    rw [div_le_div_iff₀ hvb_pos hva_pos]
    rw [div_le_div_iff₀ (X.size_pos w a) (X.size_pos w b)] at hm
    linarith
  have hle1 : w.sup (X.aff y i) ≤ w.sup (X.aff x i) := aux x y h
  have hle2 : w.sup (X.aff x i) ≤ w.sup (X.aff y i) := by
    have hy_pos : 0 < w.sup (X.aff y i) := by
      have h1 := X.coord_le_chord w x y i
      rw [w.loss_ultra, one_mul] at h1
      have hsup_pos : 0 < w.sup (X.aff x i) := by
        by_contra hn; push_neg at hn
        have h0 : w.sup (X.aff x i) = 0 := le_antisymm hn (w.sup_nonneg _)
        rw [h0, inv_zero] at h; linarith [X.chord_nonneg w x y]
      have hva_pos : 0 < w.v (X.coord x i) := by
        by_contra hn; push_neg at hn
        have h0 : w.v (X.coord x i) = 0 := le_antisymm hn (w.v.nonneg _)
        rw [X.sup_aff, h0, div_zero] at hsup_pos; exact lt_irrefl 0 hsup_pos
      rw [X.sup_aff, inv_div] at h
      have hm : w.v (X.coord x i) / X.size w x ≤ w.v (X.coord y i) / X.size w y := by
        by_contra hlt; push_neg at hlt; linarith [max_lt h hlt]
      have hvb_pos : 0 < w.v (X.coord y i) :=
        (div_pos_iff_of_pos_right (X.size_pos w y)).mp ((div_pos hva_pos (X.size_pos w x)).trans_le hm)
      rw [X.sup_aff]; exact div_pos (X.size_pos w y) hvb_pos
    exact aux y x (by rw [X.chord_comm]; exact h.trans_le (inv_anti₀ hy_pos hle1))
  exact le_antisymm hle1 hle2

variable {X w}

lemma Peak.sup_aff (hx : X.Peak w x i) : w.sup (X.aff x i) = 1 :=
  (X.peak_iff_sup_aff ..).mp hx

lemma Peak.aff_le (hx : X.Peak w x i) (j : X.ι) : w.v (X.aff x i j) ≤ 1 := by
  rw [X.v_aff, hx.eq]; exact (div_le_one (X.size_pos w x)).mpr (X.le_size w x j)

lemma Peak.aff_sub_le (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (X.aff x i - X.aff y i) ≤ X.chord w x y := by
  simpa [hx.sup_aff, hy.sup_aff] using X.aff_sub_le w hx.ne hy.ne

lemma Peak.aff_sub_eq [Mist.Ultra w.v] (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (X.aff x i - X.aff y i) = X.chord w x y := by
  have h1 := hx.aff_sub_le hy
  have h2 := X.chord_le_aff w hx.ne y
  rw [w.loss_ultra, one_mul] at h2; exact le_antisymm h1 h2

lemma Peak.aff_bound_of_chord (hx : X.Peak w x i)
    (h : X.chord w x y < (w.loss 2)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (X.aff y i) ≤ w.loss 2 := by
  simpa using X.aff_bound_of_chord w hx.ne hx.sup_aff.le (y := y) (by simpa)

lemma Peak.aff_sub_le_of_chord (hx : X.Peak w x i)
    (h : X.chord w x y < (w.loss 2)⁻¹) :
    w.sup (X.aff x i - X.aff y i) ≤ w.loss 2 * X.chord w x y := by
  obtain ⟨hy, hy'⟩ := hx.aff_bound_of_chord h
  have h1 := X.aff_sub_le w hx.ne hy
  rw [hx.sup_aff, mul_one] at h1
  calc _ ≤ X.chord w x y * w.loss 2 := h1.trans (mul_le_mul_of_nonneg_left hy' (X.chord_nonneg w x y))
    _ = _ := mul_comm _ _

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Aff ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.API ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + log (finrank ℚ K))^2 + rdLog K

class PlaceAPI : Prop where
  /-- Nonzero simultaneous approximation at arbitrary targets. -/
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ exp (a v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹

  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val
  /-- Unboundedly many primes with a residue-degree-one prime. -/
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma diffLog_nonneg (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  rw [diffLog, cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)

lemma Unram.diffLog_eq (h : Unram K p) : diffLog K p = 0 := by
  rw [diffLog, cp_norm_int_unit.mpr h]; simp

lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · rw [rdLog, eq_neg_of_add_eq_zero_left h]
    simp [diffLog, ← Finset.sum_div]
  · intro p hp
    by_contra hn
    exact hp (by beta_reduce; rw [cp_norm_int_unit.mpr (hs p hn), log_one])


section
variable {F : Type} [Field F] [NumberField F] [PlaceAPI]

lemma Divisor.small (a : Divisor F) (ha : adelicCost F ≤ a.deg) :
    ∃ x ≠ 0, a.Cost x := by
  simpa only [Cost, sub_zero] using PlaceAPI.approx a ha (fun _ => 0) (by simp) (by simp)

lemma exists_num_den (x : F) :
    ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = b * x ∧
      (∀ σ : Arch F, ‖σ a‖ ≤ exp (ht x + adelicCost F)) ∧
      (∀ σ : Arch F, ‖σ b‖ ≤ exp (ht x + adelicCost F)) := by
  let r := ht x + adelicCost F
  obtain ⟨b,hb,h⟩ := (Divisor.arch r - Divisor.bill x).small (by simp [r, Divisor.ht_eq])
  have hbx := h.mul (Divisor.cost_bill x)
  rw [sub_add_cancel, Divisor.cost_arch] at hbx
  have hb' := Divisor.cost_arch.mp (h.mono (sub_le_self _ (Divisor.bill_nonneg x)))
  refine ⟨⟨_,hbx.1⟩, ⟨_,hb'.1⟩, ?_, rfl, hbx.2, hb'.2⟩
  exact fun hn => hb (congrArg Subtype.val hn)

end

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.API ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Inertia ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])


lemma padAV_smul_pow (v : FinEmb K p) (σ : Gal(K/ℚ)) (n : ℕ) (hn : n ≠ 0) :
    (∀ x : 𝓞 K, σ • x - x^n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1) := by
  simp only [mem_padCenter]
  change (∀ x : 𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1) ↔ _
  simp only [map_sub, map_pow]
  constructor
  · intro h; exact padCongr_ext (w := padTwist v σ) hn h
  · intro h x; exact h x (finEmb_norm_le_one ..)

lemma mem_padInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ padInertia v ↔ IsInertia v σ := by
  change (∀ x : 𝓞 K, σ • x - x ∈ padCenter v) ↔ _
  unfold IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero


lemma pad_isFrob (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v) := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p), padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm

scoped instance (v : FinEmb K p) : Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)

lemma IsFrobenius.av {v : FinEmb K p} {σ} (h : IsFrobenius v σ) :
    padAV (padTwist v σ) = padAV v :=
  padCongr_norm p.prop.ne_zero fun x => h _ (finEmb_norm_le_one v x)

variable [IsGalois ℚ K]

lemma card_padInertia (v : FinEmb K p) : Nat.card (padInertia v) = padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _


lemma unram_iff_padE : Unram K p ↔ padE K p = 1 := by
  rw [Unram, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P : Ideal (𝓞 K), ∀ [P.IsPrime], P.LiesOver (padBase p) → _) ↔ _
  constructor
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)]; exact h

lemma unram_iff_inertia (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1 := by
  rw [unram_iff_padE, ← card_padInertia v, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]

lemma pad_frob_spec (v : FinEmb K p) : IsFrobenius v (frobeniusAt v) := by
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩


lemma pad_frob_unique (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v := by
  rw [← mul_inv_eq_one]
  apply (unram_iff_inertia v).mp h
  apply (mem_padInertia ..).mp
  exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
    ((pad_isFrob ..).mp (pad_frob_spec v))



lemma pad_frob_iter (v : FinEmb K p) (n : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x) =
      Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v), mul_smul, pow_succ, pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _



lemma padF_pos : 0 < padF K p := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

lemma padE_pos : 0 < padE K p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
  rw [← card_padInertia v]
  exact Nat.card_pos

lemma padCenter_card (v : FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v) = p.val ^ padF K p := by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm

open Polynomial

lemma powFixed_bound {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : R, x^q=x) : Finite R ∧ Nat.card R ≤ q := by
  classical
  let f : R[X] := X^q-X
  have hcover (x : R) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero hq)]
    simp [IsRoot.def,h]
  let : Fintype R := ⟨_,hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    (FiniteField.X_pow_card_sub_X_natDegree_eq hq).le)


lemma Unram.orderOf_frobeniusAt (h : Unram K p) (v : FinEmb K p) :
    orderOf (frobeniusAt v) = padF K p := by
  let := Ideal.Quotient.field (padCenter v)
  apply le_antisymm
  · apply orderOf_le_of_pow_eq_one padF_pos
    apply (unram_iff_inertia v).mp h
    apply (mem_padInertia ..).mp
    intro x
    change _ ∈ padCenter v
    rw [← Ideal.Quotient.eq, pad_frob_iter, ← padCenter_card v]
    let := Fintype.ofFinite (𝓞 K ⧸ padCenter v)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
    refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← pad_frob_iter, pow_orderOf_eq_one, one_smul]

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Inertia ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Asum ===
section
/-!
# Absolute summation
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {f g : World → ℝ} {K L : Amb}

private lemma lift_psum_le_field (hf : WFinite f) [NumberField K] [NumberField L]
    (hK : Over K f) (h : K ≤ L) :
    psum (fun v : Place K => f (liftWorld v)) =
      psum (fun v : Place L => f (liftWorld v)) := by
  rw [← psum_restrict (IntermediateField.inclusion h).toRingHom (hf.lift_cofinite hK)]
  exact congrArg psum (funext fun v => hK (by
    change place K (liftWorld (restrictPlace (IntermediateField.inclusion h).toRingHom v)) =
      place K (liftWorld v)
    rw [place_liftWorld, ← restrict_place h, place_liftWorld]))

lemma asum_spec :
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      asum (fun w ↦ f (place K w)) = psum f := by
  let D : Submodule ℝ (World → ℝ) :=
    { carrier := {f | WFinite f}
      zero_mem' := WFinite.zero, add_mem' := WFinite.add
      smul_mem' := fun a _ h => WFinite.const_mul h a }
  have hf (x : D) : WFinite x.val := x.property
  have hex (x : D) : ∃ a, ∀ (K : Amb) [NumberField K], Over K x.val →
      a = psum (fun v : Place K => x.val (liftWorld v)) := by
    obtain ⟨K,_,hK⟩ := (hf x).field
    exact ⟨_,fun L _ hL => (lift_psum_le_field (hf x) hK (L := K ⊔ L) le_sup_left).trans
      (lift_psum_le_field (hf x) hL le_sup_right).symm⟩
  choose a ha using hex
  let l : D →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun x y => by
        obtain ⟨K,_,hx,hy⟩ := (hf x).field₂ (hf y)
        rw [ha x K hx, ha y K hy, ha (x+y) K (fun _ _ h => congrArg₂ (·+·) (hx h) (hy h))]
        exact psum_add ((hf x).lift_cofinite hx) ((hf y).lift_cofinite hy)
      map_smul' := fun b x => by
        obtain ⟨K,_,hx⟩ := (hf x).field
        rw [ha x K hx, ha (b • x) K (fun _ _ h => congrArg (b * ·) (hx h))]
        simp only [RingHom.id_apply, smul_eq_mul, psum, ← mul_div_assoc, mul_finsum]
        rfl }
  obtain ⟨l',hl⟩ := l.exists_extend
  let P (l : (World → ℝ) →ₗ[ℝ] ℝ) :=
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      l (fun w ↦ f (place K w)) = psum f
  refine Classical.epsilon_spec (p := P) ⟨l', fun K _ f h => ?_⟩
  let x : D := ⟨_,WFinite.place h⟩
  exact (LinearMap.congr_fun hl x).trans ((ha x K (over_place f)).trans (congrArg psum
    (funext fun v => congrArg f (place_liftWorld v))))

lemma asum_congr (h : ∀ w, f w = g w) : asum f = asum g :=
  congrArg _ (funext h)

lemma asum_zero : asum (fun _ => 0) = 0 := map_zero _

lemma asum_add (f g) :
    asum (fun w => f w + g w) = asum f + asum g := map_add ..

lemma asum_neg (f) : asum (fun w => -f w) = -asum f := map_neg ..

lemma asum_sub (f g) :
    asum (fun w => f w - g w) = asum f - asum g := map_sub ..

lemma asum_const_mul (a : ℝ) (f) : asum (fun w => a * f w) = a * asum f :=
  map_smul asum a f

lemma asum_mul_const (f) (a : ℝ) : asum (fun w => f w * a) = asum f * a := by
  simp_rw [mul_comm _ a]; exact asum_const_mul ..

lemma asum_sum {ι : Type*} (s : Finset ι) (f : ι → World → ℝ) :
    asum (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, asum (f i) := by
  rw [← map_sum]; exact asum_congr fun _ => (Finset.sum_apply ..).symm

lemma asum_lift (hf : WFinite f) [NumberField K] (hK : Over K f) :
    asum f = psum (fun v : Place K => f (liftWorld v)) := by
  rw [← asum_spec K _ (hf.lift_cofinite hK)]
  exact asum_congr fun w => (hK.lift_place w).symm

lemma asum_nonneg (hf : WFinite f) (h : ∀ w, 0 ≤ f w) : 0 ≤ asum f := by
  obtain ⟨K,_,hK⟩ := hf.field
  rw [asum_lift hf hK]
  exact psum_nonneg fun _ => h _

lemma asum_mono (hf : WFinite f) (hg : WFinite g) (h : ∀ w, f w ≤ g w) :
    asum f ≤ asum g := by
  rw [← sub_nonneg, ← asum_sub]
  exact asum_nonneg (hg.sub hf) fun w => sub_nonneg.mpr (h w)

lemma asum_wact (hf : WFinite f) (e : AutC) :
    asum (fun w => f (wact w e)) = asum f := by
  obtain ⟨K,_,hK⟩ := hf.field
  let i := (K.equivMap e.toRingHom.toRatAlgHom).toRingHom
  rw [asum_lift hf hK, ← psum_restrict i (hf.lift_cofinite hK),
    ← asum_spec _ _ (cofinite_restrict i (hf.lift_cofinite hK))]
  exact asum_congr fun w => hK ((place_wact w e).trans (place_liftWorld _).symm)

section Algebraic

lemma over_v {x} (hx : x ∈ K) : Over K (fun w => w.v x) :=
  over_iff.mpr (fun w g hg => by simp [hg x hx])

lemma cofinite_v_le_one {x} (hx : x ∈ alg) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v x ≤ 1 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_le_one (⟨x,hK⟩ : K))

lemma cofinite_v_eq_one {x} (hx : x ∈ alg) (hx0 : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (Conjectures.Bsd.ShaAvCoarseV1.World.fin e).v x = 1 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_eq_one (x := (⟨x,hK⟩ : K))
    (fun h => hx0 (congrArg Subtype.val h)))

lemma WFinite.log_v {x} (hx : x ∈ alg) : WFinite (fun w => Real.log (w.v x)) := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact (place (cofinite_log (⟨x,hK⟩ : K))).congr fun w =>
    congrArg Real.log (place_abs w ⟨x,hK⟩)

lemma asum_log_v {x} (hx : x ∈ alg) : asum (fun w => Real.log (w.v x)) = 0 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  rw [← psum_log (⟨x,hK⟩ : K), ← asum_spec K _ (cofinite_log _)]
  exact asum_congr fun w => congrArg Real.log (place_abs w ⟨x,hK⟩).symm

end Algebraic

/-- Weights depending only on places of ℚ. -/
def wbase {α : Type*} (x : α) (f : Nat.Primes → α) : World → α
  | .inf _ => x
  | .fin (p := p) _ => f p

lemma over_wbase {α : Type*} (x : α) (f : Nat.Primes → α) : Over K (wbase x f) :=
  over_iff.mpr fun w _ _ => by cases w <;> rfl

lemma WFinite.wbase (x : ℝ) {f : Nat.Primes → ℝ} (hf : ∀ᶠ p in cofinite, f p = 0) :
    WFinite (wbase x f) :=
  ⟨⟨⊥, inferInstance, over_wbase ..⟩, hf.mono fun _ h _ => h⟩

lemma asum_wbase (x : ℝ) (s : Finset Nat.Primes)
    {f : Nat.Primes → ℝ} (hf : ∀ p ∉ s, f p = 0) :
    asum (wbase x f) = x + ∑ p ∈ s, f p := by
  let g : Place (⊥ : Amb) → ℝ
    | .arch _ => x
    | .fin v => f v.1
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    rw [cofinite_place,cofinite_finPlace]
    filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with p hp v
    exact hf p hp
  rw [asum_congr (g := fun w => g (place ⊥ w)) (fun w => by cases w <;> rfl),
    asum_spec _ _ hg, psum_expect s (fun p hp _ => hf p hp)]
  simp [g]

def winf (x : ℝ) : World → ℝ := wbase x fun _ => 0

lemma WFinite.winf (x : ℝ) : WFinite (winf x) :=
  .wbase _ (Eventually.of_forall fun _ => rfl)

lemma asum_winf (x : ℝ) : asum (winf x) = x := by
  rw [winf, asum_wbase _ ∅ (fun _ _ => rfl), Finset.sum_empty, add_zero]

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Green.Asum ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Chill ===
section
/-! # Norms in unramified extensions

If inertia fixes x and f^d fixes x, resolve over the d-th unramified field
using the traces of x times powers of roots of unity. Fourier inversion
using a primitive (p^d-1)-st root. An exact norm witness over ℚp drops out.
Here f is any arithmetic Frobenius. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

variable {p}
open IsUltrametricDist

def chill (f : GLoc p) (d : ℕ) (x : QL p) : QL p :=
  ∑ i ∈ Finset.range d, (f ^ i) x

lemma norm_chill (f : GLoc p) (d : ℕ) (x : QL p) : ‖chill f d x‖ ≤ ‖x‖ := by
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_gloc _ x).le

variable {f : GLoc p} {d : ℕ} {x : QL p}

lemma inertia_fixed_map (h : ∀ g ∈ inertia p, g x = x) (k : GLoc p) :
    ∀ g ∈ inertia p, g (k x) = k x := by
  intro g hg
  simpa using congrArg k (h _ (Subgroup.Normal.conj_mem' inferInstance g hg k))

lemma Froben.chill_mem (hf : Froben p f) (hi : ∀ g ∈ inertia p, g x = x) (h : (f ^ d) x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = chill f d x := by
  apply hf.fixed
  · intro g hg
    rw [chill, map_sum]
    exact Finset.sum_congr rfl fun _ _ => inertia_fixed_map hi _ g hg
  rw [chill, map_sum]
  simpa only [pow_zero, AlgEquiv.one_apply, add_left_inj, AlgEquiv.mul_apply, Finset.sum_range_succ, h, pow_succ'] using
    (Finset.sum_range_succ' (fun i : ℕ => (f ^ i) x) d).symm

/-- Fourier inversion, avoiding any division by d. -/
lemma chill_resolve (hd : 0 < d) {n : ℕ} {z : QL p}
    (hz : z ^ n = 1) (hz' : z ≠ 0)
    (hm : ∀ i < d, i ≠ 0 → (f ^ i) z ≠ z) (x : QL p) :
    ∑ j ∈ Finset.range n, chill f d (x * z ^ j) * z⁻¹ ^ j = x * n := by
  simp only [chill, Finset.sum_mul, map_mul, map_pow, mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp [hz']
  · intro i hi hi'
    have he : (f ^ i) z * z⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq hz']; exact hm _ (Finset.mem_range.mp hi) hi'
    rw [geom_sum_eq he, mul_pow, ← map_pow, inv_pow, hz, map_one, inv_one, one_mul,
      sub_self, zero_div, mul_zero]

lemma Froben.root_iter (hf : Froben p f) {n : ℕ} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) (i : ℕ) :
    (f ^ i) x = x ^ (p : ℕ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hf.root_action hx hn, map_pow, ih,
      pow_succ, pow_mul]

lemma Froben.cycle (hf : Froben p f) (hd : 0 < d) (hx : IsPrimitiveRoot x ((p : ℕ)^d - 1)) :
    (f ^ d) x = x ∧ ∀ i < d, i ≠ 0 → (f ^ i) x ≠ x := by
  have hgt (i : ℕ) (hi : i ≠ 0) : 1 < (p : ℕ)^i := one_lt_pow₀ p.2.one_lt hi
  constructor
  · rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)]
    nth_rw 1 [← Nat.sub_add_cancel (hgt d hd.ne').le]
    rw [pow_succ, hx.pow_eq_one, one_mul]
  intro i hi hi' h
  rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)] at h
  have h₁ := pow_lt_pow_right₀ p.2.one_lt hi
  have h₂ := hgt i hi'
  exact (by omega : ¬ (p : ℕ)^d - 1 ≤ (p : ℕ)^i - 1)
    (Nat.le_of_dvd (by omega) (hx.dvd_of_pow_eq_one _ (by
      apply mul_right_cancel₀ (hx.ne_zero (by omega))
      rw [← pow_succ, Nat.sub_add_cancel h₂.le, h, one_mul])))

lemma norm_nat_unit (p : Nat.Primes) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : ‖(n : QL p)‖ = 1 := by
  rw [← small_ne_zero, small_natCast]
  exact mt (CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hn

lemma unram_norm (h : ∀ g ∈ inertia p, g x = x) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ := by
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨d,hd,e⟩ := gal_period _ f x
  let n := (p : ℕ)^d - 1
  have ht : ¬(p : ℕ) ∣ n := tame_degree p hd
  have hn : n ≠ 0 := mt (fun e => e.symm ▸ dvd_zero _) ht
  let z := via p (zeta n)
  have hz : IsPrimitiveRoot z n := via_primitive p hn
  obtain ⟨hp,hm⟩ := hf.cycle hd hz
  have hz1 := norm_of_root p hn hz.pow_eq_one
  obtain ⟨j,_,hj⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn) (fun j => chill f d (x * z^j) * z⁻¹^j)
  rw [chill_resolve hd hz.pow_eq_one (hz.ne_zero hn) hm, norm_mul, norm_nat_unit p ht, mul_one,
    norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one] at hj

  have hi : ∀ g ∈ inertia p, g (x*z^j) = x*z^j := by
    intro g hg
    rw [map_mul, map_pow, h g hg, inertia_root p hg hz.pow_eq_one ht]
  obtain ⟨y,hy⟩ := hf.chill_mem hi (d := d) (by rw [map_mul, map_pow, e, hp])
  refine ⟨y, ?_⟩
  rw [← norm_ratQL p, hy]
  exact le_antisymm hj ((norm_chill ..).trans (by simp [hz1]))

lemma norm_p_pos (p : Nat.Primes) : 0 < ‖((p : ℕ) : QL p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma unram_zpow (hx : x ≠ 0) (h : ∀ g ∈ inertia p, g x = x) :
    ∃ n : ℤ, ‖x‖ = ‖((p : ℕ) : QL p)‖ ^ n := by
  obtain ⟨y,hy⟩ := unram_norm h
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy ▸ norm_pos_iff.mpr hx)
  exact ⟨y.valuation, by rw [hy, Padic.norm_eq_zpow_neg_valuation hy0, zpow_neg, norm_p, inv_zpow]⟩

lemma unram_bound (h : ∀ g ∈ inertia p, g x = x) (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖((p : ℕ) : QL p)‖ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n,hn⟩ := unram_zpow h0 h
  have ha := zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)
  have : 0 < n := by
    by_contra! hn'
    apply hx.not_ge
    simpa [hn] using ha.antitone hn'
  simpa [hn] using ha.antitone (show 1 ≤ n by omega)

lemma finite_orbit (H : Subgroup (GLoc p)) (x : QL p) :
    (Set.range fun g : H => (g : GLoc p) x).Finite :=
  (finite_gal_range ℚ_[p] x).subset (Set.range_subset_iff.mpr fun _ => ⟨_,rfl⟩)

lemma unram_orbit_norm (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ ^ (Set.range fun g : inertia p => (g : GLoc p) x).ncard = ‖((p : ℕ) : QL p)‖ ^ n := by
  classical
  let hs := finite_orbit (inertia p) x
  let s := hs.toFinset
  let y := ∏ z ∈ s, z
  have normz (z) (hz : z ∈ s) : ‖z‖ = ‖x‖ := by
    obtain ⟨g,rfl⟩ := hs.mem_toFinset.mp hz
    exact norm_gloc _ _
  have hy : ‖y‖ = ‖x‖ ^ s.card := by
    rw [show y = ∏ z ∈ s, z from rfl, norm_prod, Finset.prod_congr rfl normz, Finset.prod_const]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact pow_pos (norm_pos_iff.mpr hx) _)

  rw [Set.ncard_eq_toFinset_card _ hs, ← hy]
  apply unram_zpow hy0
  intro g hg
  dsimp [y]
  rw [map_prod]
  refine Finset.prod_bijective g g.bijective (fun z => ?_) (fun _ _ => rfl)
  rw [hs.mem_toFinset, hs.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨g*a,Subgroup.mul_mem _ hg a.2⟩,rfl⟩
  rintro ⟨a,ha⟩
  change (a : GLoc p) x = g z at ha
  exact ⟨⟨g⁻¹*a,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) a.2⟩,
    show g⁻¹ ((a : GLoc p) x) = z by rw [ha]; simp⟩

lemma norm_rational (hx : x ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), 0 < d ∧ ‖x‖^d = ‖((p : ℕ) : QL p)‖^m := by
  obtain ⟨m,hm⟩ := unram_orbit_norm hx
  exact ⟨_,m,(Set.range_nonempty _).ncard_pos (finite_orbit _ _),hm⟩

lemma orbit_lower {d : ℕ} (hx : ‖x‖^d = ‖((p : ℕ) : QL p)‖) :
    d ≤ (Set.range fun g : inertia p => (g : GLoc p) x).ncard := by
  obtain rfl | hd := eq_or_ne d 0
  · exact Nat.zero_le _
  have h0 : x ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow hd] at hx
    exact (norm_p_pos p).ne hx
  obtain ⟨m,hm⟩ := unram_orbit_norm h0

  let c := (Set.range fun g : inertia p => (g : GLoc p) x).ncard
  have hc : (c : ℤ) = m * d := by
    apply (zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, zpow_natCast, ← hm, pow_right_comm, hx]
  apply Nat.le_of_dvd ((Set.range_nonempty _).ncard_pos (finite_orbit _ _))
  exact_mod_cast show (d : ℤ) ∣ c from hc ▸ dvd_mul_left _ _
end OAI.NumberTheory.RankCircuits.XL.North
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Chill ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Reembed ===
section

namespace SAV

/-- Every AV allows a projective reembedding satisfying the Standard
hypotheses. The chosen isomorphism on varieties preserves the group law
and intertwines conjugation by the same field automorphisms. -/
class ReembedKit : Prop where
  reembed (X : AV) : ∃ (Y : AV) (e : X ≃+ Y),
    X.Reg Y e ∧ Y.Reg X e.symm ∧ Y.Standard ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x)

export ReembedKit (reembed)

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Line.Reembed ===

-- === BEGIN OAI.NumberTheory.ShaAV.Torus.API ===
section
/-!
# Interface to torus uniformization for torsion
-/

noncomputable section

namespace SAV

def AV.torsion (X : AV) (n : ℕ) : AddSubgroup X := (nsmulAddMonoidHom n).ker

theorem AV.mem_torsion (X : AV) (n : ℕ) (x : X) : x ∈ X.torsion n ↔ n • x = 0 := Iff.rfl

class TorusKit : Prop where
  torus (X : AV) : ∃ e : X ≃+ Torus X.g, @Continuous _ _ _ X.toPV.top e.symm

namespace AV

variable [hT : TorusKit] (X : AV)
include hT

theorem nsmul_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : X => n • x :=
  Torus.nsmul_surjective (TorusKit.torus X).choose n hn

theorem g_pos_iff : 0 < X.g ↔ Nontrivial X :=
  Torus.pos_iff (TorusKit.torus X).choose

def torsionEquiv (n : ℕ) (hn : 0 < n) :
    X.torsion n ≃+ (Fin (2 * X.g) → ZMod n) :=
  Torus.torsionEquiv (TorusKit.torus X).choose n hn

theorem torsion_card (n : ℕ) (hn : 0 < n) :
    Nat.card (X.torsion n) = n ^ (2 * X.g) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr (X.torsionEquiv n hn).toEquiv]
  simp [Nat.card_eq_fintype_card]

instance torsion_finite (n : ℕ) [NeZero n] : Finite (X.torsion n) :=
  Finite.of_equiv _ (X.torsionEquiv n (NeZero.pos n)).toEquiv.symm

theorem dense_torsion (ℓ : ℕ) (hl : 1 < ℓ) (s : Set X) (hs : X.IsClosed s)
    (ht : ∀ (m : ℕ) (x : X), (ℓ ^ m) • x = 0 → x ∈ s) :
    s = Set.univ := by
  letI := X.toPV.top
  obtain ⟨e,he⟩ := TorusKit.torus X
  have hs' : {x : Torus X.g | ∃ m : ℕ, (ℓ ^ m) • x = 0} ⊆ e.symm ⁻¹' s := by
    rintro x ⟨m,hx⟩
    exact ht m _ (by rw [← map_nsmul, hx, map_zero])
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  exact closure_minimal hs' (hs.preimage he) (Torus.dense_torsion X.g ℓ hl x)

theorem dense_torsion' {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d)
    (h : ∀ x : X, IsOfFinAddOrder x → f x = 0) :
    f = 0 := by
  have hclose : X.IsClosed (Function.support f)ᶜ := by
    letI := X.toPV.top
    apply isOpen_compl_iff.mp
    rw [compl_compl]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨d,f,hf,rfl⟩
  have ht (m : ℕ) (x : X) (hx : (2 ^ m : ℕ) • x = 0) :
      x ∈ (Function.support f)ᶜ := by
    exact not_not.mpr (h x (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, by positivity, hx⟩))
  have he := X.dense_torsion 2 (by decide) _ hclose ht
  funext x
  exact not_not.mp (show x ∈ (Function.support f)ᶜ from he.symm ▸ Set.mem_univ _)

end AV
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Torus.API ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Complex ===
section
/-!
# Realizing embeddings into the ambient field

Given an embedding `i` of the algebraic closure into ℂ, we restrict
automorphisms of ℂ to the algebraic closure. We use this to inflate
cocycles, following `ShaFiniteness.Descent`.
-/


noncomputable section


namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

/-- Range as ambient subfield. -/
def image (f : K →ₐ[k] ℂ) : Amb :=
  f.fieldRange.toSubfield.toIntermediateField (SubfieldClass.ratCast_mem _)

instance (f : K →ₐ[k] ℂ) [NumberField K] : NumberField (image f) :=
  NumberField.of_ringEquiv _ _ (AlgEquiv.ofInjective f f.injective).toRingEquiv

def gEquiv (f : K →ₐ[k] ℂ) (g : fixer (image f)) : ℂ ≃ₐ[k] ℂ :=
  { g.val with commutes' x := g.property _ ⟨_, f.commutes x⟩ }

/-- Ambient action on points. -/
def ambient (A : AbVar k) (f : K →ₐ[k] ℂ) :
    GAction (image f) (A.Point ℂ) where
  act g := A.map (gEquiv f g).toAlgHom
  act_one := A.map_id
  act_mul g h := A.map_comp (gEquiv f g).toAlgHom (gEquiv f h).toAlgHom
  act_add g := map_add (A.map (gEquiv f g).toAlgHom)

lemma ambient_descent (A : AbVar k) (f : K →ₐ[k] ℂ) (P : A.Point ℂ) :
    (∀ g, (ambient A f).act g P = P) ↔ ∃ Q, A.map f Q = P := by
  constructor
  · intro h
    apply spec_descent_of_fixed (X := A.sch) f (fun g => (gEquiv f g).toAlgHom) _ P h
    intro x hx
    exact (mem_iff_fixed (K := image f)).mpr fun g hg => hx ⟨g, hg⟩
  · rintro ⟨Q, rfl⟩ g
    have h : (gEquiv f g).toAlgHom.comp f = f :=
      AlgHom.ext fun x => g.property _ ⟨x, rfl⟩
    change A.map (gEquiv f g).toAlgHom (A.map f Q) = _
    rw [← A.map_comp, h]

variable (i : AlgebraicClosure K →ₐ[k] ℂ)

abbrev base := i.comp (toClosure k K)

/-- Image number field. -/
abbrev ground := image (base i)

lemma exists_cut (g : fixer (ground i)) : ∃ σ : GK K, ∀ x, i (σ x) = g.val (i x) :=
  embeddings_differ i ((gEquiv (base i) g).toAlgHom.comp i) fun x =>
    (g.property _ ⟨x, rfl⟩).symm

/-- Restriction to the algebraic closure. -/
def cut : fixer (ground i) →* GK K :=
  MonoidHom.mk' (fun g => (exists_cut i g).choose) fun g h => by
    ext x
    apply (show Function.Injective i from i.injective)
    rw [AlgEquiv.mul_apply, (exists_cut i g).choose_spec, (exists_cut i h).choose_spec]
    exact (exists_cut i (g*h)).choose_spec x

lemma cut_apply (g) (x) : i (cut i g x) = g.val (i x) := (exists_cut i g).choose_spec x

lemma cut_surjective [NumberField K] : Function.Surjective (cut i) := by
  intro σ
  haveI : Countable (AlgebraicClosure K) := by
    haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K _
    exact countable_alg _
  obtain ⟨g, hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair i.toRingHom (i.toRingHom.comp σ.toRingHom)
  change ∀ x, g (i x) = i (σ x) at hg
  have h : g ∈ fixer (ground i) := by
    rintro _ ⟨x, rfl⟩
    exact (hg _).trans (congrArg i (σ.commutes x))
  refine ⟨⟨g, h⟩, ?_⟩
  ext x
  exact i.injective ((cut_apply _ _ _).trans (hg x))

variable {L : Type} [Field L] [Algebra k L] (j : AlgebraicClosure L →ₐ[k] ℂ)

/-- Align lifts over a given embedding. -/
lemma compatible (q : K →ₐ[k] L) (h : (base j).comp q = base i) :
    ∃ f : Lift k K L, f.base = q ∧ j.comp f.top = i := by
  let f := Lift.of q
  obtain ⟨σ, hσ⟩ := embeddings_differ (j.comp f.top) i (by
    intro x
    rw [AlgHom.comp_apply, f.comm]
    exact DFunLike.congr_fun h x)
  exact ⟨⟨q, f.top.comp (galHom k σ),
    fun x => (congrArg f.top (σ.commutes x)).trans (f.comm x)⟩, rfl, AlgHom.ext hσ⟩

lemma cut_compatible (f : Lift k K L) (h : j.comp f.top = i)
    (g : fixer (ground i)) (hg : g.val ∈ fixer (ground j)) :
    f.res (cut j ⟨g.val, hg⟩) = cut i g := by
  ext x
  apply (show Function.Injective i from i.injective)
  rw [cut_apply]
  rw [← DFunLike.congr_fun h x, ← DFunLike.congr_fun h (f.res _ x), AlgHom.comp_apply,
    f.res_spec, cut_apply]
  rfl

end SAV.Descent
end
end
-- === END OAI.NumberTheory.ShaAV.Descent.Complex ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Basic ===
section
/-!
# Basic API for actions and twists

Adapted from `ShaFiniteness.Twist.Basic`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K L : Amb} {X Y : Type*} {x y : X}

/-- Inclusion on automorphism groups. -/
def incl (h : F ≤ K) : fixer K →* fixer F :=
  Subgroup.inclusion (fixer_le.mpr h)

@[simp] lemma incl_val (h : F ≤ K) (g : fixer K) : (incl h g).val = g.val := rfl

namespace Action

variable (A : Action F X)


@[simp] lemma act_inv_act (g : fixer F) (x : X) :
    A.act g⁻¹ (A.act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] lemma act_act_inv (g : fixer F) (x : X) :
    A.act g (A.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_injective (g : fixer F) : Function.Injective (A.act g) :=
  (Function.LeftInverse.injective <| A.act_inv_act g)

open scoped Classical in
/-- Extension by identity for automorphisms not fixing `F`. -/
def actAll (g : AutC) : X → X :=
  if h : Fixes g F then A.act ⟨g, h⟩ else id

lemma actAll_eq {g : AutC} (h : Fixes g F) : A.actAll g = A.act ⟨g, h⟩ :=
  dif_pos h

@[simp] lemma actAll_val (g : fixer F) : A.actAll g.val = A.act g :=
  A.actAll_eq g.property

lemma rest_act (h : F ≤ K) (g : fixer K) :
    (A.rest h).act g = A.act (incl h g) := rfl

variable {A}

lemma Defined.mono (hx : A.Defined K x) (h : K ≤ L) : A.Defined L x :=
  fun g hg => hx g (hg.mono h)

lemma Defined.act_eq (hx : A.Defined F x) (g : fixer F) : A.act g x = x :=
  hx g g.property

lemma defined_iff : A.Defined F x ↔ ∀ g, A.act g x = x :=
  ⟨Defined.act_eq, fun h g _ => h g⟩

lemma Defined.act_congr (hx : A.Defined K x) {g g' : fixer F}
    (h : ∀ z ∈ K, g.val z = g'.val z) : A.act g x = A.act g' x := by
  apply A.act_injective g⁻¹
  rw [act_inv_act, ← act_mul]
  exact (hx (g⁻¹ * g') (mem_fixer_iff.mpr h)).symm

lemma Defined.act (hx : A.Defined K x) (g : fixer F) :
    A.Defined (K.map g.val.toRingHom.toRatAlgHom) (A.act g x) :=
  fun _ h => by
    rw [← act_mul]
    exact hx.act_congr fun z hz => h _ ⟨z,hz,rfl⟩

lemma Defined.smooth [NumberField K] (hx : A.Defined K x) : A.Smooth x :=
  ⟨K, inferInstance, hx⟩

lemma Smooth.act (hx : A.Smooth x) (g : fixer F) : A.Smooth (A.act g x) := by
  obtain ⟨K, _, h⟩ := hx
  exact (h.act g).smooth

lemma Smooth.alg (hx : A.Smooth x) : A.Defined alg x := by
  obtain ⟨K, _, h⟩ := hx
  exact h.mono (le_alg _)

lemma exists_common {ι : Type*} [Finite ι] (x : ι → X) (h : ∀ i, A.Smooth (x i)) :
    ∃ K : Amb, NumberField K ∧ ∀ i, A.Defined K (x i) := by
  choose K hK hd using h
  exact ⟨⨆ i, K i, inferInstance, fun i => (hd i).mono (le_iSup K i)⟩

lemma Defined.rest (hx : A.Defined L x) (h : F ≤ K) : (A.rest h).Defined L x :=
  fun g hg => hx (incl h g) hg

lemma Smooth.rest (hx : A.Smooth x) (h : F ≤ K) : (A.rest h).Smooth x := by
  obtain ⟨_, _, h'⟩ := hx
  exact (h'.rest h).smooth

lemma defined_rest_iff (h : F ≤ K) : (A.rest h).Defined L x ↔ A.Defined (K ⊔ L) x :=
  ⟨fun hx g hg => hx ⟨g.val, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
    fun hx g hg => hx (incl h g) (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma smooth_rest_iff [NumberField K] (h : F ≤ K) :
    (A.rest h).Smooth x ↔ A.Smooth x := by
  refine ⟨?_, fun hx => hx.rest h⟩
  rintro ⟨_, _, hx⟩
  exact ((defined_rest_iff h).mp hx).smooth

lemma Defined.map (hx : A.Defined K x) {B : Action F Y} (f : X → Y)
    (hf : ∀ g z, f (A.act g z) = B.act g (f z)) : B.Defined K (f x) :=
  fun g hg => by rw [← hf, hx g hg]

lemma Smooth.map (hx : A.Smooth x) {B : Action F Y} (f : X → Y)
    (hf : ∀ g z, f (A.act g z) = B.act g (f z)) : B.Smooth (f x) := by
  obtain ⟨_, _, hx⟩ := hx
  exact (hx.map f hf).smooth

end Action

variable [AddCommGroup X] (A : GAction F X)

namespace GAction

@[simp] lemma actHom_apply (g : fixer F) (x : X) : A.actHom g x = A.act g x := rfl

@[simp] lemma act_zero (g : fixer F) : A.act g 0 = 0 := (A.actHom g).map_zero

lemma act_neg (g : fixer F) (x : X) : A.act g (-x) = -A.act g x := (A.actHom g).map_neg _

lemma act_sub (g : fixer F) (x y : X) :
    A.act g (x-y) = A.act g x - A.act g y :=
  (A.actHom g).map_sub _ _

lemma act_nsmul (g : fixer F) (n : ℕ) (x : X) : A.act g (n • x) = n • A.act g x :=
  map_nsmul (A.actHom g) _ _

lemma act_zsmul (g : fixer F) (n : ℤ) (x : X) : A.act g (n • x) = n • A.act g x :=
  map_zsmul (A.actHom g) _ _

lemma defined_zero (K : Amb) : A.Defined K 0 :=
  fun g _ => A.act_zero g

/-- Subgroup of points defined over the composite `F ⊔ K`. -/
def fixed (K : Amb) : AddSubgroup X where
  carrier := {x | A.Defined K x}; add_mem' hx hy g hg := by rw [act_add, hx g hg, hy g hg]
  zero_mem' := A.defined_zero K
  neg_mem' hx g hg := by rw [act_neg, hx g hg]

lemma smooth_zero : A.Smooth 0 := (A.defined_zero ⊥).smooth

end GAction

variable {A}

namespace Action

lemma Defined.add (hx : A.Defined K x) (hy : A.Defined K y) : A.Defined K (x + y) :=
  (A.fixed K).add_mem hx hy

lemma Defined.neg (hx : A.Defined K x) : A.Defined K (-x) :=
  (A.fixed K).neg_mem hx

lemma Defined.sub (hx : A.Defined K x) (hy : A.Defined K y) : A.Defined K (x - y) :=
  (A.fixed K).sub_mem hx hy

lemma Defined.nsmul (hx : A.Defined K x) (n : ℕ) : A.Defined K (n • x) :=
  (A.fixed K).nsmul_mem hx n

lemma Defined.zsmul (hx : A.Defined K x) (n : ℤ) : A.Defined K (n • x) :=
  (A.fixed K).zsmul_mem hx n

lemma Smooth.add (hx : A.Smooth x) (hy : A.Smooth y) : A.Smooth (x + y) := by
  obtain ⟨K, _, hx⟩ := hx
  obtain ⟨L, _, hy⟩ := hy
  exact ((hx.mono le_sup_left).add (hy.mono le_sup_right)).smooth

lemma Smooth.neg (hx : A.Smooth x) : A.Smooth (-x) := by
  obtain ⟨_, _, hx⟩ := hx
  exact hx.neg.smooth

lemma Smooth.sub (hx : A.Smooth x) (hy : A.Smooth y) : A.Smooth (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Smooth.nsmul (hx : A.Smooth x) (n : ℕ) : A.Smooth (n • x) :=
  hx.map _ (fun g x => (A.act_nsmul g n x).symm)

lemma Smooth.zsmul (hx : A.Smooth x) (n : ℤ) : A.Smooth (n • x) :=
  hx.map _ (fun g x => (A.act_zsmul g n x).symm)

end Action

namespace Twist

variable (T : Twist A) {p : Nat.Primes}

lemma act_apply (g : fixer F) (x : X) : T.act g x = T.coc g + A.act g x := by
  simpa only [zero_add, coc] using T.act_add_auto g 0 x

lemma coc_mul (g h : fixer F) : T.coc (g*h) = T.coc g + A.act g (T.coc h) :=
  (T.act_mul g h 0).trans (T.act_apply g _)

@[simp] lemma coc_one : T.coc 1 = 0 := T.act_one 0

lemma act_sub_auto (g : fixer F) (x y : X) :
    T.act g (x-y) = T.act g x - A.act g y := by
  rw [sub_eq_add_neg, act_add_auto, A.act_neg, sub_eq_add_neg]

lemma sub_act (g : fixer F) (x y : X) :
    T.act g x - T.act g y = A.act g (x-y) := by
  rw [act_apply, act_apply, A.act_sub]
  abel

lemma defined_iff (h : T.Defined K 0) : T.Defined K x ↔ A.Defined K x :=
  forall_congr' fun g => forall_congr' fun hg => by
    rw [act_apply, show T.coc g = 0 from h g hg, zero_add]

lemma smooth_iff : T.Smooth x ↔ A.Smooth x := by
  obtain ⟨K, _, h⟩ := T.smooth_zero
  constructor
  · rintro ⟨L, _, hx⟩
    exact ((T.defined_iff (h.mono le_sup_left)).mp (hx.mono le_sup_right)).smooth
  · rintro ⟨L, _, hx⟩
    exact ((T.defined_iff (h.mono le_sup_left)).mpr (hx.mono le_sup_right)).smooth

lemma coc_smooth (g : fixer F) : A.Smooth (T.coc g) :=
  T.smooth_iff.mp (T.smooth_zero.act g)

lemma ctr_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : T.ctr e = T.ctr e' := by
  simpa only [Action.act_one] using T.cov e e' 1 (fun z => (h z).symm)

end Twist

namespace Action

variable {T : Twist A}

lemma Defined.add_auto (hx : T.Defined K x) (hy : A.Defined K y) :
    T.Defined K (x + y) :=
  fun g hg => by rw [T.act_add_auto, hx g hg, hy g hg]

lemma Defined.sub_auto (hx : T.Defined K x) (hy : A.Defined K y) :
    T.Defined K (x - y) :=
  fun g hg => by rw [T.act_sub_auto, hx g hg, hy g hg]

lemma Defined.sub_twist (hx : T.Defined K x) (hy : T.Defined K y) :
    A.Defined K (x - y) :=
  fun g hg => by rw [← T.sub_act, hx g hg, hy g hg]

end Action

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Basic ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Wild ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

def stable (v : FinEmb K p) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
  one_mem' := fun _ => rfl
  mul_mem' {σ τ} h g := fun x => (h (τ x)).trans (g x)
  inv_mem' {σ} h x := by simpa using (h (σ⁻¹ x)).symm

lemma mem_stable (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ stable v ↔ padAV (v.comp σ) = padAV v :=
  by rw [DFunLike.ext_iff]; rfl

variable [IsGalois ℚ K]


lemma stable_target {y : K} (hy : IsDual p y) (hne : y ≠ 0) (v : FinEmb K p) (z : ℚ)
    (hz : ‖(z : Cp p)‖ ≤ ‖v y‖) :
    ‖(finrank ℚ K : Cp p) * z‖ ≤ 1 := by
  classical
  have hp (w : FinEmb K p) : 0 < ‖w y‖ := norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
  let x := (z : K) / y
  have hx : ‖v x‖ ≤ 1 := by
    rwa [show v x = z / v y by simp [x], norm_div, div_le_one (hp v)]
  obtain ⟨t,h,h'⟩ := weak_single v x hx (fun w => 1 / ‖w y‖) (fun w => one_div_pos.mpr (hp w))
  let f (σ : Gal(K/ℚ)) : Cp p := if σ ∈ stable v then z else 0
  have hb (σ : Gal(K/ℚ)) : f σ - v (σ (t * y)) ∈ cpInt p := by
    let w : FinEmb K p := v.comp σ
    change ‖f σ - w (t * y)‖ ≤ 1
    rw [norm_sub_rev, map_mul]
    unfold f
    split
    · rename_i hσ
      have e : w x * w y = z := by rw [← map_mul, div_mul_cancel₀ _ hne, map_ratCast]
      rw [← e, ← sub_mul, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h w ((mem_stable ..).mp hσ)).le
    · rename_i hσ
      rw [sub_zero, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h' w (mt (mem_stable ..).mpr hσ)).le
  have hsum : (∑ σ, f σ) ∈ cpInt p := by
    have ha : (∑ σ : Gal(K/ℚ), v (σ (t * y))) ∈ cpInt p := by
      rw [← map_sum, ← trace_eq_sum_automorphisms, eq_ratCast, map_ratCast]
      exact hy t
    rw [← sub_add_cancel (∑ σ, f σ) (∑ σ : Gal(K/ℚ), v (σ (t * y))), ← Finset.sum_sub_distrib]
    exact add_mem (sum_mem fun _ _ => hb _) ha
  have e : (∑ σ, f σ) = Nat.card (stable v) * z := by
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr 2
    exact (Fintype.card_subtype _).symm
  obtain ⟨n,hn⟩ := (stable v).card_subgroup_dvd_card
  rw [← IsGalois.card_aut_eq_finrank, hn, mul_comm _ n, Nat.cast_mul, mul_assoc, ← e]
  exact mul_mem (natCast_mem (cpInt p) _) hsum


lemma dual_bound {y : K} (hy : IsDual p y) (v : FinEmb K p) :
    ‖v (((p.val : ℚ) * finrank ℚ K) • y)‖ ≤ 1 := by
  have hd : (finrank ℚ K : Cp p) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hp : (p.val : Cp p) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  by_cases hn : y = 0
  · simp [hn]
  rw [Rat.smul_def, map_mul, map_ratCast, norm_mul]
  by_contra! h
  have e := stable_target hy hn v (((p.val : ℚ) * finrank ℚ K)⁻¹) (by
    rw [Rat.cast_inv, norm_inv, inv_eq_one_div, div_le_iff₀' (by push_cast; exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
    exact h.le)
  push_cast at e
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr hp)] at e
  exact (cp_p_lt p).not_ge e

open Real

lemma diff_bound :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖ := by
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have h := discr_lb (K := K) p ((p.val : ℚ) * finrank ℚ K) (fun _ => dual_bound)
  push_cast at h
  rw [norm_mul, cp_norm_p] at h
  have hp : 0 < (p.val : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.prop.pos)
  have hd' : 0 < ‖(finrank ℚ K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hd.ne')
  have h := log_le_log (pow_pos (mul_pos hp hd') _) h
  rw [log_pow, log_mul hp.ne' hd'.ne', log_inv] at h
  rw [diffLog, div_le_iff₀ hd]
  linarith

lemma nat_log_sum {n : ℕ} (hn : n ≠ 0) (s : Finset Nat.Primes) :
    - (∑ p ∈ s, log ‖(n : Cp p)‖) ≤ log n := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_nat_unit hn)
  have h := rat_product_formula n
  push_cast at h
  rw [abs_of_nonneg (by positivity), finsum_eq_sum_of_support_subset _ (s := s ∪ t)] at h
  · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro p _ _
    apply neg_nonneg.mpr; exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
  · intro p hp
    exact Finset.mem_union_right _ (by_contra fun hn => hp (by beta_reduce; rw [ht p hn, log_one]))

lemma rd_bound (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val := by
  rw [rdLog_sum s hs]
  apply le_trans (Finset.sum_le_sum fun p _ => diff_bound (p := p) (K := K))
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
  exact add_le_add (nat_log_sum finrank_pos.ne' s) le_rfl

end PadTrace

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Wild ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.API ===
section
/-!
# Ramification toolkit: interface

We need local control, including for non-normal fields. `localDiff K e` is
a normalized log different per place; `diffLog K p` is its average over
embeddings; `rdLog K` sums the latter over primes p.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Real Module IntermediateField

variable {K L : Amb} {p : Nat.Primes}

/-- The field generated by ℚp and prime-to-p roots of unity. -/
def ur (e : Pad p) : Amb :=
  padQ e ⊔ adjoin ℚ {x | ∃ m : ℕ, ¬ p.val ∣ m ∧ x ^ m = 1}

/-- Absolute inertia. -/
def inertia (e : Pad p) : Subgroup AutC :=
  fixer (ur e)

lemma fixes_padQ_of_inertia {e : Pad p} {g : AutC} (h : g ∈ inertia e) :
    Fixes g (padQ e) :=
  (show Fixes g (ur e) from h).mono le_sup_left

/-- Interface of ramification results needed for the switching step. -/
class Pads : Prop where
  uniformizer (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) :
    ∃ x : K, 0 < ‖e x‖ ∧ ‖e x‖ < 1 ∧ ∀ y : K, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖
  residue {p : Nat.Primes} {e : Pad p} {g : AutC} (h : g ∈ inertia e)
      {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1
  localDiff_nonneg (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : 0 ≤ localDiff K e
  localDiff_le {K L : Amb} [NumberField K] [NumberField L] {p : Nat.Primes} {e : Pad p}
      (h : ∀ g ∈ inertia e, Fixes g K → Fixes g L) :
    localDiff L e ≤ localDiff K e
  localDiff_eq {K : Amb} [NumberField K] {p : Nat.Primes} {e : Pad p} :
    localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K
  localDiff_sup (K L : Amb) [NumberField K] [NumberField L] {p : Nat.Primes} (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e
  localDiff_extension {K L : Amb} [NumberField K] [NumberField L]
      {p : Nat.Primes} (e : Pad p) (h : K ≤ L)
      {d : ℕ} (hd : finrank ℚ L ≤ d * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + log p.val + log d
  localDiff_map (K : Amb) [NumberField K] (g : AutC) {p : Nat.Primes} (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e)
  localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (e : Pad p) :
    localDiff K e = diffLog K p
  unram_iff {K : Amb} [NumberField K] {p : Nat.Primes} :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0
  rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L
  rdLog_le {K L : Amb} [NumberField K] [NumberField L]
      (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
      (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
      (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p
  rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom) = rdLog K

namespace Pads
variable [Pads] [NumberField K] [NumberField L]

lemma localDiff_mono (h : L ≤ K) (e : Pad p) : localDiff L e ≤ localDiff K e :=
  localDiff_le fun _ _ hg => hg.mono h

lemma localDiff_local {e : Pad p} (h : L ≤ K ⊔ padQ e) : localDiff L e ≤ localDiff K e :=
  localDiff_le fun _ hI hg => (hg.sup (fixes_padQ_of_inertia hI)).mono h

lemma unram_iff_inertia : Unram K p ↔ ∀ e : Pad p, ∀ g ∈ inertia e, Fixes g K := by
  simp only [unram_iff, localDiff_eq]

lemma unram_le (h : ∀ e : Pad p, localDiff L e ≤ localDiff K e) (hu : Unram K p) :
    Unram L p :=
  unram_iff.mpr fun e => ((h e).trans_eq (unram_iff.mp hu e)).antisymm (localDiff_nonneg _ _)

lemma unram_mono (h : L ≤ K) : Unram K p → Unram L p :=
  unram_le (localDiff_mono h)

lemma unram_sup (hK : Unram K p) (hL : Unram L p) : Unram ↥(K ⊔ L) p :=
  unram_iff_inertia.mpr fun e g hg =>
    (unram_iff_inertia.mp hK e g hg).sup (unram_iff_inertia.mp hL e g hg)

lemma unram_map (g : AutC) (hK : Unram K p) : Unram (K.map g.toRingHom.toRatAlgHom) p :=
  unram_iff.mpr fun _ => (localDiff_map ..).trans (unram_iff.mp hK _)

lemma localDiff_bot (e : Pad p) : localDiff ⊥ e = 0 :=
  localDiff_eq.mpr fun _ _ => fixes_bot _

lemma localDiff_bound (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e ≤ log p.val + log (finrank ℚ K) := by
  simpa [localDiff_bot] using localDiff_extension e (bot_le (a := K))
    (d := finrank ℚ K) (Nat.le_mul_of_pos_right _ finrank_pos)

lemma rdLog_mono_of_localDiff (h : ∀ p, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K := by
  simpa using rdLog_le ∅ 0 (by simp) (fun p _ => h p)

lemma rdLog_mono (h : L ≤ K) : rdLog L ≤ rdLog K :=
  rdLog_mono_of_localDiff fun _ => localDiff_mono h

end Pads
end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.API ===

end Conjectures.Bsd.ShaAvCoarsePoincareDescent

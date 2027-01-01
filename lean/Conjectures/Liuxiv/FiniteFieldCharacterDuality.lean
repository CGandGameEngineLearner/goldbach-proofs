import Mathlib
noncomputable section
namespace Liuxiv.FiniteFieldCharacterDuality

variable {k : Type*} [Field k] [Finite k] (ψ : AddChar k ℂ) (hψ : ψ ≠ 0)
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

include hψ in
theorem shift_bijective : Function.Bijective ψ.mulShift := by
  let _ := Fintype.ofFinite k
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ), AddChar.card_eq.symm⟩

include hψ in
theorem separates (x y : k) (he : ∀ t, ψ (t*x) = ψ (t*y)) : x = y := by
  apply (shift_bijective ψ hψ).injective
  apply AddChar.ext
  intro t
  rw [AddChar.mulShift_apply, AddChar.mulShift_apply, mul_comm x, mul_comm y, he]

include hψ in
theorem detects (x : k) : (∀ t, ψ (t*x) = 1) ↔ x = 0 := by
  constructor
  · exact fun h => separates ψ hψ x 0 (fun t => by rw [h, mul_zero, AddChar.map_zero_eq_one])
  · rintro rfl t
    rw [mul_zero, AddChar.map_zero_eq_one]

variable (χ φ : AddChar V ℂ)

def restrict (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (χ : AddChar V ℂ) (x : V) : AddChar k ℂ :=
  χ.compAddMonoidHom (LinearMap.toSpanSingleton k V x).toAddMonoidHom

omit [Finite k] in
theorem restrict_apply (x : V) (t : k) : restrict k χ x t = χ (t • x) := rfl

include hψ in
theorem exists_scalar (x : V) : ∃! a : k, ∀ t : k, ψ (t*a) = χ (t • x) := by
  obtain ⟨a, ha⟩ := (shift_bijective ψ hψ).surjective (restrict k χ x)
  have h (t : k) : ψ (t*a) = χ (t • x) := by
    rw [mul_comm]
    exact DFunLike.congr_fun ha t
  exact ⟨a, h, fun b hb => separates ψ hψ b a fun t => (hb t).trans (h t).symm⟩

def scalar (x : V) : k := (exists_scalar ψ hψ χ x).choose

theorem eval_scalar (x : V) (t : k) : ψ (t * scalar ψ hψ χ x) = χ (t • x) :=
  (exists_scalar ψ hψ χ x).choose_spec.1 t

theorem scalar_apply (x : V) : ψ (scalar ψ hψ χ x) = χ x := by
  simpa only [one_mul, one_smul] using eval_scalar ψ hψ χ x 1

theorem scalar_add (x y : V) : scalar ψ hψ χ (x+y) = scalar ψ hψ χ x + scalar ψ hψ χ y := by
  apply separates ψ hψ
  intro t
  rw [mul_add, AddChar.map_add_eq_mul, eval_scalar, eval_scalar, eval_scalar,
    smul_add, AddChar.map_add_eq_mul]

theorem scalar_smul (t : k) (x : V) : scalar ψ hψ χ (t • x) = t * scalar ψ hψ χ x := by
  apply separates ψ hψ
  intro a
  rw [← mul_assoc, eval_scalar, eval_scalar, mul_smul]

def form (ψ : AddChar k ℂ) (hψ : ψ ≠ 0) (χ : AddChar V ℂ) : Module.Dual k V where
  toFun := scalar ψ hψ χ
  map_add' := scalar_add ψ hψ χ
  map_smul' := scalar_smul ψ hψ χ

theorem form_apply (x : V) : ψ (form ψ hψ χ x) = χ x :=
  scalar_apply ψ hψ χ x

theorem factor_unique (L : Module.Dual k V) (he : ∀ x, ψ (L x) = χ x) :
    L = form ψ hψ χ := by
  apply LinearMap.ext
  intro x
  apply separates ψ hψ
  intro t
  rw [← smul_eq_mul, ← map_smul, he]
  exact (eval_scalar ψ hψ χ x t).symm

theorem kernel (x : V) : form ψ hψ χ x = 0 ↔ ∀ t : k, χ (t • x) = 1 := by
  rw [← detects ψ hψ]
  exact forall_congr' fun t => (congrArg (· = 1) (eval_scalar ψ hψ χ x t)).to_iff

omit [Finite k] in
def attached (L : Module.Dual k V) : AddChar V ℂ :=
  ψ.compAddMonoidHom L.toAddMonoidHom

omit [Finite k] in
theorem attached_apply (L : Module.Dual k V) (x : V) : attached ψ L x = ψ (L x) := rfl

theorem attached_form : attached ψ (form ψ hψ χ) = χ :=
  AddChar.ext _ _ (form_apply ψ hψ χ)

theorem form_attached (L : Module.Dual k V) : form ψ hψ (attached ψ L) = L :=
  (factor_unique ψ hψ _ L (fun _ => rfl)).symm

theorem form_add : form ψ hψ (χ+φ) = form ψ hψ χ + form ψ hψ φ := by
  symm
  apply factor_unique
  intro x
  rw [LinearMap.add_apply, AddChar.map_add_eq_mul, form_apply, form_apply, AddChar.add_apply]

def equivalence (ψ : AddChar k ℂ) (hψ : ψ ≠ 0) (V : Type*) [AddCommGroup V] [Module k V] : AddChar V ℂ ≃+ Module.Dual k V where
  toFun := form ψ hψ
  invFun := attached ψ
  left_inv := attached_form ψ hψ
  right_inv := form_attached ψ hψ
  map_add' := form_add ψ hψ

theorem form_eq_iff : form ψ hψ χ = form ψ hψ φ ↔ χ = φ :=
  (equivalence ψ hψ V).injective.eq_iff

theorem form_zero : form ψ hψ (0 : AddChar V ℂ) = 0 :=
  map_zero (equivalence ψ hψ V)

theorem form_zero_iff : form ψ hψ χ = 0 ↔ χ = 0 := by
  rw [← form_zero ψ hψ, form_eq_iff]

theorem form_surjective (hn : χ ≠ 0) : Function.Surjective (form ψ hψ χ) :=
  LinearMap.surjective_iff_ne_zero.mpr (mt (form_zero_iff ψ hψ χ).mp hn)

theorem pullback (T : W →ₗ[k] V) :
    form ψ hψ (χ.compAddMonoidHom T.toAddMonoidHom) = (form ψ hψ χ).comp T := by
  symm
  apply factor_unique
  exact fun x => form_apply ψ hψ χ (T x)

theorem vanishing (U : Submodule k V) :
    U ≤ LinearMap.ker (form ψ hψ χ) ↔ ∀ x ∈ U, χ x = 1 := by
  constructor
  · intro h x hx
    rw [← form_apply ψ hψ χ x, LinearMap.mem_ker.mp (h hx), AddChar.map_zero_eq_one]
  · intro h x hx
    exact (kernel ψ hψ χ x).mpr fun t => h _ (U.smul_mem t hx)

theorem sum_formula {ι : Type*} (s : Finset ι) (f : ι → V) :
    ψ (∑ i ∈ s, form ψ hψ χ (f i)) = χ (∑ i ∈ s, f i) := by
  rw [← map_sum, form_apply]

theorem depends_on_finite_sum {ι : Type*} (s : Finset ι) (f : ι → V) (x : V)
    (he : ∀ t : k, χ (t • (x - ∑ i ∈ s, f i)) = 1) :
    form ψ hψ χ x = ∑ i ∈ s, form ψ hψ χ (f i) := by
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  exact (kernel ψ hψ χ _).mpr he

section Trace

variable (E : Type*) [Field E] [Finite E] [Algebra k E]

omit [Finite k] [Finite E] in
def extend : AddChar E ℂ := attached ψ (Algebra.trace k E)

omit [Finite k] [Finite E] in
theorem extend_apply (t : E) : extend ψ E t = ψ (Algebra.trace k E t) := rfl

include hψ in
theorem extend_ne : extend ψ E ≠ 0 := by
  intro he
  apply hψ
  apply AddChar.ext
  intro t
  obtain ⟨a, rfl⟩ := Algebra.trace_surjective k E t
  exact DFunLike.congr_fun he a

variable [Module E W] [IsScalarTower k E W] (θ : AddChar W ℂ)

theorem trace_form (x : W) :
    Algebra.trace k E (form (extend ψ E) (extend_ne ψ hψ E) θ x) = form ψ hψ θ x := by
  let L := (form (extend ψ E) (extend_ne ψ hψ E) θ).restrictScalars k
  have he := factor_unique ψ hψ θ ((Algebra.trace k E).comp L)
    (fun y => form_apply (extend ψ E) (extend_ne ψ hψ E) θ y)
  exact DFunLike.congr_fun he x

theorem traced_kernel (x : W) :
    form (extend ψ E) (extend_ne ψ hψ E) θ x = 0 ↔ ∀ a : E, form ψ hψ θ (a • x) = 0 := by
  constructor
  · intro he a
    rw [← trace_form ψ hψ E θ, map_smul, he, smul_zero, map_zero]
  · intro he
    apply (kernel _ (extend_ne ψ hψ E) θ x).mpr
    intro a
    rw [← form_apply ψ hψ θ, he, AddChar.map_zero_eq_one]

end Trace

section Prime

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)

theorem prime_ne : AddChar.traceChar k hz ≠ 0 :=
  AddChar.traceChar_ne_one hz

omit [Finite k] in
theorem prime_apply (a : k) :
    AddChar.traceChar k hz a = AddChar.zmodChar p hz.pow_eq_one (Algebra.trace (ZMod p) k a) := rfl

theorem prime_factor (x : V) :
    χ x = ζ ^ (Algebra.trace (ZMod p) k (form (AddChar.traceChar k hz) (prime_ne hz) χ x)).val := by
  exact (form_apply _ (prime_ne hz) χ x).symm.trans (AddChar.traceChar_apply hz _)

theorem prime_detects (x : V) :
    χ x = 1 ↔ Algebra.trace (ZMod p) k (form (AddChar.traceChar k hz) (prime_ne hz) χ x) = 0 := by
  rw [← form_apply (AddChar.traceChar k hz) (prime_ne hz) χ x]
  exact AddChar.traceChar_apply_eq_one_iff hz

include hz in
theorem exists_trace (χ : AddChar V ℂ) :
    ∃! L : Module.Dual k V, ∀ x : V, χ x = ζ ^ (Algebra.trace (ZMod p) k (L x)).val := by
  refine ⟨form _ (prime_ne hz) χ, prime_factor χ hz, ?_⟩
  intro L hL
  apply factor_unique
  intro x
  rw [AddChar.traceChar_apply, hL]

variable (E : Type*) [Field E] [Finite E] [Algebra k E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) k E]

theorem tower : extend (AddChar.traceChar k hz) E = AddChar.traceChar E hz := by
  apply AddChar.ext
  intro x
  rw [extend_apply, AddChar.traceChar_apply, AddChar.traceChar_apply, Algebra.trace_trace]

end Prime

end Liuxiv.FiniteFieldCharacterDuality

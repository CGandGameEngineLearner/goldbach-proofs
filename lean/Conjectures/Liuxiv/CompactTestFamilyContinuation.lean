import Conjectures.LanglandsBridges.CompactTestsUniversalModule
import Conjectures.LanglandsBridges.TorusTestModuleSpecialization
import Conjectures.Liuxiv.TaylorDifferenceInduction

noncomputable section
namespace Liuxiv.CompactTestFamilyContinuation

abbrev Grid (r : ℕ) := Fin r → ℤ

def block {A : Type} [CommRing A] {r s : ℕ}
    (c : Fin s → Grid r → A) (a : Fin s → Grid r) (f : Grid r → A) : Grid r → A :=
  (List.ofFn fun j => (a j, c j (a j))).foldl
    (fun g p z => g (z + p.1) - p.2 * g z) f

def pairing {X A : Type} [CommRing A] [Algebra ℂ A]
    (v : X →₀ ℂ) (f : X → A) : A :=
  Finsupp.linearCombination ℂ f v

variable {R L X Q I W : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    [Fintype Q] [Fintype I]
    {r b : Q → ℕ} {s : I → Q → ℕ}
    (θ : (q : Q) → Fin (b q) → Grid (r q) → (X →₀ ℂ))
    (χ : (i : I) → (q : Q) → Fin (s i q) → (Multiplicative (Grid (r q)) →* Rˣ))
    (m : I → W → (X →₀ R)) (rhs : I → W → R)

def spans : Prop :=
  Submodule.span ℂ {v : X →₀ ℂ | ∃ q j z, θ q j z = v} = ⊤

def equations {A : Type} [Field A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A)
    (i : I) (f : X → A) : Prop :=
  (∀ q j a z, block (fun l u => φ (χ i q l (Multiplicative.ofAdd u) : R))
    a (fun v => pairing (θ q j v) f) z = 0) ∧
  ∀ w, (m i w).sum (fun x c => φ c * f x) = φ (rhs i w)

def jetBound (γ : R →ₐ[ℂ] PowerSeries ℂ) (i : I) (k : ℕ) (f : X → ℂ) : Prop :=
  ∀ q j (a : Fin (k+1) → Fin (s i q) → Grid (r q)) z,
    (List.ofFn a).foldl
      (fun g t => block (fun l u => PowerSeries.constantCoeff
        (γ (χ i q l (Multiplicative.ofAdd u) : R))) t g)
      (fun v => pairing (θ q j v) f) z = 0

variable {d : ℕ} (e : AddMonoidAlgebra ℂ (Grid d) ≃ₐ[ℂ] R)
    (Ω : Set (Fin d → ℂ)) (ev : Ω → R →ₐ[ℂ] ℂ)
    (E : I → Ω → X → ℂ)

section Fraction
variable [Algebra ℂ L] [IsScalarTower ℂ R L]

section Universal

private def raiseTest (R : Type) [CommRing R] [Algebra ℂ R] {X : Type} :
    (X →₀ ℂ) →ₗ[ℂ] (X →₀ R) :=
  Finsupp.linearCombination ℂ (fun x => Finsupp.single x 1)

omit [IsDomain R] [Fintype Q] in
private theorem raised_span (R : Type) [CommRing R] [Algebra ℂ R] (hspan : spans θ) :
    Submodule.span R {v : X →₀ R | ∃ q j z, raiseTest R (θ q j z) = v} = ⊤ := by
  let N := Submodule.span R {v : X →₀ R | ∃ q j z, raiseTest R (θ q j z) = v}
  have hle : ⊤ ≤ (N.restrictScalars ℂ).comap (raiseTest R) := by
    rw [← show Submodule.span ℂ {v | ∃ q j z, θ q j z = v} = ⊤ from hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,j,z,rfl⟩
    exact Submodule.subset_span ⟨q,j,z,rfl⟩
  apply top_unique
  rw [← Finsupp.span_single_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,c,rfl⟩
  have hx : raiseTest R (Finsupp.single x (1 : ℂ)) ∈ N := hle (Submodule.mem_top)
  rw [raiseTest, Finsupp.linearCombination_single, one_smul] at hx
  change Finsupp.single x c ∈ N
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using N.smul_mem c hx

private def diffs {D A B : Type} [Add D] [CommRing A] [AddCommGroup B] [Module A B]
    (l : List (D × A)) (f : D → B) : D → B :=
  l.foldl (fun g p z => g (z + p.1) - p.2 • g z) f

private def table {D A : Type} {n : ℕ} (c : Fin n → D → A) (a : Fin n → D) :=
  List.ofFn fun j => (a j, c j (a j))

private theorem map_diffs {D A B C : Type} [Add D] [CommRing A] [CommRing B]
    [AddCommGroup C] [Module A C] (φ : A →+* B) (g : C → B)
    (ha : ∀ x y, g (x-y) = g x - g y) (hs : ∀ a x, g (a • x) = φ a * g x)
    (l : List (D × A)) (f : D → C) (z : D) :
    g (diffs l f z) = diffs (l.map (fun p => (p.1, φ p.2))) (fun t => g (f t)) z := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    unfold diffs at *
    simp only [List.foldl_cons, List.map_cons, ih, ha, hs, smul_eq_mul]

private def rel (i : I) : Submodule R (X →₀ R) :=
  Submodule.span R {v | ∃ q j a z, diffs
    (table (fun l u => (χ i q l (Multiplicative.ofAdd u) : R)) a)
    (fun u => raiseTest R (θ q j u)) z = v}

private abbrev Tests (i : I) := (X →₀ R) ⧸ rel θ χ i

private def gen (i : I) (x : X) : Tests θ χ i := (rel θ χ i).mkQ (Finsupp.single x 1)

private def solves {A : Type} [Field A] (φ : R →+* A) (i : I) (g : Tests θ χ i → A) : Prop :=
  (∀ x y, g (x+y) = g x + g y) ∧ (∀ c : R, ∀ x, g (c • x) = φ c * g x) ∧
    ∀ w, g ((rel θ χ i).mkQ (m i w)) = φ (rhs i w)

omit [Fintype I] in
private theorem finite_tests (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
    (hspan : spans θ) (i : I) : Module.Finite R (Tests θ χ i) :=
  (Conjectures.LanglandsBridges.CompactTestsUniversalModule R L X Q r b (s i)
    (fun q j z => raiseTest R (θ q j z)) (χ i) (raised_span θ R hspan)).1

omit [IsDomain R] [Fintype Q] [Fintype I] in
private theorem coord_sum {A : Type} [Field A] (φ : R →+* A) (i : I) (g : Tests θ χ i → A)
    (ha : ∀ x y, g (x+y) = g x + g y) (hs : ∀ c : R, ∀ x, g (c • x) = φ c * g x)
    (v : X →₀ R) : g ((rel θ χ i).mkQ v) = v.sum (fun x c => φ c * g (gen θ χ i x)) := by
  let _ : Module R A := Module.compHom A φ
  let t : Tests θ χ i →ₗ[R] A := { toFun := g, map_add' := ha, map_smul' := hs }
  have he : t.comp (rel θ χ i).mkQ = Finsupp.linearCombination R (g ∘ gen θ χ i) := by
    apply Finsupp.lhom_ext
    intro x c
    rw [Finsupp.linearCombination_single]
    change _ = c • t ((rel θ χ i).mkQ (Finsupp.single x 1))
    rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  exact (LinearMap.congr_fun he v).trans (Finsupp.linearCombination_apply R v)

omit [IsDomain R] [Fintype Q] [Fintype I] in
private theorem coords_inj {A : Type} [Field A] (φ : R →+* A) (i : I)
    {g g' : Tests θ χ i → A} (h : solves θ χ m rhs φ i g) (h' : solves θ χ m rhs φ i g')
    (he : g ∘ gen θ χ i = g' ∘ gen θ χ i) : g = g' := by
  funext x
  obtain ⟨v, rfl⟩ := (rel θ χ i).mkQ_surjective x
  rw [coord_sum θ χ φ i g h.1 h.2.1, coord_sum θ χ φ i g' h'.1 h'.2.1]
  exact Finset.sum_congr rfl fun a _ => congrArg (φ (v a) * ·) (congrFun he a)

omit [IsDomain R] [Fintype Q] [Fintype I] in
private theorem correspondence {A : Type} [Field A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A)
    (i : I) (f : X → A) : equations θ χ m rhs φ i f ↔
      ∃ g, solves θ χ m rhs φ.toRingHom i g ∧ g ∘ gen θ χ i = f := by
  let _ : Module R A := Module.compHom A φ.toRingHom
  let T := Finsupp.linearCombination R f
  have hp (v : X →₀ ℂ) : T (raiseTest R v) = pairing v f := by
    induction v using Finsupp.induction_linear with
    | zero => simp [pairing]
    | add x y hx hy => simp only [map_add, hx, hy, pairing]
    | single x c =>
      unfold T pairing raiseTest
      rw [Finsupp.linearCombination_single, Finsupp.smul_single,
        Algebra.smul_def, mul_one, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      change φ (algebraMap ℂ R c) * f x = _
      rw [φ.commutes, Algebra.smul_def]
  have hd (q : Q) (j : Fin (b q)) (a : Fin (s i q) → Grid (r q)) (z : Grid (r q)) :
      T (diffs (table (fun l u => (χ i q l (Multiplicative.ofAdd u) : R)) a)
        (fun u => raiseTest R (θ q j u)) z) =
      block (fun l u => φ (χ i q l (Multiplicative.ofAdd u) : R)) a
        (fun v => pairing (θ q j v) f) z := by
    rw [map_diffs φ.toRingHom T (map_sub T) (fun c x => map_smul T c x)]
    simp only [hp, table, List.map_ofFn]
    rfl
  constructor
  · intro h
    have hk : rel θ χ i ≤ LinearMap.ker T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,j,a,z,rfl⟩
      exact (hd q j a z).trans (h.1 q j a z)
    let g := (rel θ χ i).liftQ T hk
    refine ⟨g, ⟨map_add g, fun c x => map_smul g c x, fun w => ?_⟩, ?_⟩
    · change T (m i w) = _
      exact (Finsupp.linearCombination_apply R _).trans (h.2 w)
    · funext x
      change Finsupp.linearCombination R f (Finsupp.single x 1) = f x
      rw [Finsupp.linearCombination_single, one_smul]
  · rintro ⟨g,hg,he⟩
    have ht (v : X →₀ R) : T v = g ((rel θ χ i).mkQ v) := by
      rw [coord_sum θ χ φ.toRingHom i g hg.1 hg.2.1]
      unfold T
      rw [← he]
      exact Finsupp.linearCombination_apply R _
    constructor
    · intro q j a z
      rw [← hd, ht]
      have hz : g 0 = 0 := by simpa using (hg.2.1 0 0)
      apply Eq.trans _ hz
      apply congrArg g
      apply LinearMap.mem_ker.mp
      rw [Submodule.ker_mkQ]
      exact Submodule.subset_span ⟨q,j,a,z,rfl⟩
    · intro w
      have hw := (ht (m i w)).trans (hg.2.2 w)
      exact hw

end Universal

section Specialization

omit [IsDomain R] [Fintype I] [Fintype Q] in
omit [IsFractionRing R L] [Algebra ℂ L] [IsScalarTower ℂ R L] in
private theorem coord_span (i : I) (g : Tests θ χ i →ₗ[R] L) :
    Submodule.span R (Set.range (g ∘ gen θ χ i)) = g.range := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ ⟨x,hx⟩ => ⟨gen θ χ i x,hx⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := (rel θ χ i).mkQ_surjective y
    let N := Submodule.span R (Set.range (g ∘ gen θ χ i))
    change g ((rel θ χ i).mkQ v) ∈ N
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]; exact N.zero_mem
    | add a b ha hb => rw [map_add,map_add]; exact N.add_mem ha hb
    | single x c =>
      have hx : g ((rel θ χ i).mkQ (Finsupp.single x 1)) ∈ N := Submodule.subset_span ⟨x,rfl⟩
      have hh := N.smul_mem c hx
      rwa [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at hh

omit [Fintype I] in
private theorem member (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra ℂ L] [IsScalarTower ℂ R L]
    (hspan : spans θ) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hx : ∀ (x : Ω) j, x.val j ≠ 0)
    (hev : ∀ (x : Ω) (v : Grid d) (c : ℂ),
      ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j)
    (hsol : ∀ i x f, equations θ χ m rhs (ev x) i f ↔ f = E i x) (i : I) :
    ∃ f : X → L,
      (∀ g, equations θ χ m rhs (IsScalarTower.toAlgHom ℂ R L) i g ↔ g = f) ∧
      (Submodule.span R (Set.range f)).FG ∧
      ∀ x₀ : Ω, ∃ (p : R) (Y : X → R), p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
        (∀ a, algebraMap R L (Y a) = algebraMap R L p * f a) ∧
        (∀ x a, ev x (Y a) = ev x p * E i x a) := by
  have := finite_tests θ χ L hspan i
  have hex (x : Ω) : ∃! g, solves θ χ m rhs (ev x).toRingHom i g := by
    obtain ⟨g, hg, he⟩ := (correspondence θ χ m rhs (ev x) i _).mp ((hsol i x _).mpr rfl)
    refine ⟨g, hg, fun t ht => coords_inj θ χ m rhs _ i ht hg ?_⟩
    exact ((hsol i x _).mp ((correspondence θ χ m rhs (ev x) i _).mpr ⟨t, ht, rfl⟩)).trans he.symm
  obtain ⟨_, g, hg, hclear⟩ := Conjectures.LanglandsBridges.TorusTestModuleSpecialization
    d Ω R L e.toRingEquiv (fun x => (ev x).toRingHom) (Tests θ χ i) W
    (fun w => (rel θ χ i).mkQ (m i w)) (rhs i) ho hne hx hev hex
  refine ⟨g ∘ gen θ χ i, ?_, ?_, ?_⟩
  · intro f
    rw [correspondence]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact congrArg (fun u => u ∘ gen θ χ i) ((hg t).mp ht)
    · rintro rfl
      exact ⟨g, (hg g).mpr rfl, rfl⟩
  · rw [coord_span]
    exact Module.Finite.iff_fg.mp (Module.Finite.range _)
  · intro x₀
    obtain ⟨p, y, hp, hp₀, he, hy⟩ := hclear x₀
    refine ⟨p, y ∘ gen θ χ i, hp, hp₀, fun a => he _, ?_⟩
    intro x a
    obtain ⟨t, ht, heq⟩ := (correspondence θ χ m rhs (ev x) i _).mp ((hsol i x _).mpr rfl)
    rw [← heq]
    exact hy x t ht _

omit [IsDomain R] [Algebra ℂ R] [IsFractionRing R L] [Algebra ℂ L] [IsScalarTower ℂ R L] in
private theorem family_finite (F : I → X → L)
    (hf : ∀ i, (Submodule.span R (Set.range (F i))).FG) :
    Module.Finite R (Submodule.span R (Set.range fun p : I × X => F p.1 p.2)) := by
  have he : (Set.range fun p : I × X => F p.1 p.2) = ⋃ i, Set.range (F i) := by
    ext y
    simp [Set.mem_range, Prod.exists]
  rw [he, Submodule.span_iUnion, Module.Finite.iff_fg]
  exact Submodule.fg_iSup _ hf

omit [IsFractionRing R L] [Algebra ℂ L] [IsScalarTower ℂ R L] in
private theorem clear_family (F : I → X → L) (x₀ : Ω)
    (hclear : ∀ i, ∃ (p : R) (Y : X → R), p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
        (∀ a, algebraMap R L (Y a) = algebraMap R L p * F i a) ∧
        (∀ x a, ev x (Y a) = ev x p * E i x a)) :
    ∃ (p : R) (Y : I → X → R), p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
        (∀ i a, algebraMap R L (Y i a) = algebraMap R L p * F i a) ∧
        (∀ x i a, ev x (Y i a) = ev x p * E i x a) := by
  classical
  choose p y hp hp₀ hf he using hclear
  let t := fun i => ∏ j ∈ Finset.univ.erase i, p j
  have ht (i) : t i * p i = ∏ j, p j := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  refine ⟨∏ i, p i, fun i a => t i * y i a, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i), ?_, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp₀ i
  · intro i a
    rw [map_mul, hf, ← mul_assoc, ← map_mul, ht]
  · intro x i a
    rw [map_mul, he, ← mul_assoc, ← map_mul, ht]

end Specialization

section Differences
variable {D A : Type} [AddCommGroup D] [CommRing A]

private def delta (p : D × A) (f : D → A) : D → A := fun z => f (z+p.1) - p.2 * f z

private theorem commute_one (p : D × A) (l : List (D × A)) (f : D → A) :
    diffs l (delta p f) = delta p (diffs l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons t l ih =>
    change diffs l (delta t (delta p f)) = delta p (diffs l (delta t f))
    rw [← ih]
    congr 1
    funext z
    simp only [delta, add_right_comm z t.1 p.1]
    ring

private theorem commute_all (l m : List (D × A)) (f : D → A) :
    diffs l (diffs m f) = diffs m (diffs l f) := by
  induction m generalizing f with
  | nil => rfl
  | cons t m ih =>
    change diffs l (diffs m (delta t f)) = diffs m (delta t (diffs l f))
    rw [ih, commute_one]

private theorem mul_diffs (l : List (D × A)) (c : A) (f : D → A) :
    diffs l (fun z => c * f z) = fun z => c * diffs l f z := by
  induction l generalizing f with
  | nil => rfl
  | cons t l ih =>
    change diffs l (delta t (fun z => c * f z)) = fun z => c * diffs l (delta t f) z
    rw [← ih]
    congr 1
    funext z
    unfold delta
    ring

private theorem zero_diffs (l : List (D × A)) : diffs l (fun _ => (0 : A)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change diffs l (fun _ => 0 - t.2 * 0) = _
    simpa only [mul_zero, sub_zero] using ih

private theorem add_diffs (l : List (D × A)) (f g : D → A) :
    diffs l (fun z => f z + g z) = fun z => diffs l f z + diffs l g z := by
  induction l generalizing f g with
  | nil => rfl
  | cons t l ih =>
    change diffs l (delta t (fun z => f z + g z)) = fun z =>
      diffs l (delta t f) z + diffs l (delta t g) z
    rw [← ih]
    congr 1
    funext z
    unfold delta
    ring

private theorem mapTable {B : Type} [CommRing B] {n : ℕ} (φ : A →+* B)
    (c : Fin n → D → A) (a : Fin n → D) (f : D → A) (z : D) :
    φ (diffs (table c a) f z) =
      diffs (table (fun j u => φ (c j u)) a) (fun t => φ (f t)) z := by
  rw [map_diffs φ φ (map_sub φ) (fun t x => map_mul φ t x)]
  simp only [table, List.map_ofFn]
  rfl

open PowerSeries

private theorem coeffTable {n : ℕ} (k : ℕ) (c : Fin n → D → ℂ) (a : Fin n → D)
    (f : D → PowerSeries ℂ) :
    (fun z => coeff k (diffs (table (fun j u => C (c j u)) a) f z)) =
      diffs (table c a) (fun z => coeff k (f z)) := by
  induction n generalizing f with
  | zero => simp [diffs, table]
  | succ n ih =>
    simp only [diffs, table, List.ofFn_succ, List.foldl_cons, smul_eq_mul]
    have he := ih (fun j => c j.succ) (fun j => a j.succ)
      (fun z => f (z + a 0) - C (c 0 (a 0)) * f z)
    simp only [diffs, table, map_sub, coeff_C_mul, smul_eq_mul] at he
    exact he

-- The frozen block has zero constant term on every solution. Dividing its
-- output by X gives another solution, since every pair of blocks commutes.
private theorem order_bound {n : ℕ} (c : Fin n → D → PowerSeries ℂ)
    (f : D → PowerSeries ℂ) (hf : ∀ a z, diffs (table c a) f z = 0)
    (k : ℕ) (l : List (Fin n → D)) (hl : k < l.length) :
    l.foldl (fun g a => diffs (table (fun j u => constantCoeff (c j u)) a) g)
      (fun z => coeff k (f z)) = fun _ => 0 := by
  induction l generalizing f k with
  | nil => simp at hl
  | cons a l ih =>
    let b := fun j u => constantCoeff (c j u)
    let t := table (fun j u => C (b j u)) a
    have hz (z) : X ∣ diffs t f z := by
      apply X_dvd_iff.mpr
      unfold t b
      rw [mapTable]
      simp only [constantCoeff_C]
      have he := congrArg constantCoeff (hf a z)
      rw [mapTable, map_zero] at he
      exact he
    choose g hg using hz
    have hfun : diffs t f = fun z => X * g z := funext hg
    have hsol (a' : Fin n → D) (z : D) : diffs (table c a') g z = 0 := by
      apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
      have he := commute_all (table c a') t f
      rw [hfun, mul_diffs, show diffs (table c a') f = fun _ => 0 from funext (hf a'),
        zero_diffs] at he
      rw [mul_zero]
      exact congrFun he z
    rw [List.foldl_cons]
    change l.foldl _ (diffs (table b a) (fun z => coeff k (f z))) = _
    rw [← coeffTable]
    change l.foldl _ (fun z => coeff k (diffs t f z)) = _
    rw [hfun]
    cases k with
    | zero =>
      have h0 : (fun z => coeff 0 (X * g z)) = fun _ => 0 := by
        funext z
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      rw [h0]
      clear ih hl
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.foldl_cons, zero_diffs]; exact ih
    | succ k =>
      have he : (fun z => coeff (k+1) (X * g z)) = fun z => coeff k (g z) := by
        funext z
        simpa only [pow_one, mul_comm] using coeff_mul_X_pow (g z) 1 k
      rw [he]
      exact ih g hsol k (by simp at hl; omega)

end Differences

section Tables
variable {D : Type} [AddCommGroup D]

private abbrev Character (D : Type) [AddCommGroup D] := Multiplicative D →* ℂˣ

private def values {n : ℕ} (c : Fin n → Character D) (j : Fin n) (x : D) : ℂ :=
  c j (Multiplicative.ofAdd x)

private theorem table_join {m n : ℕ} (c : Fin m → Character D) (d : Fin n → Character D)
    (a : Fin (m+n) → D) :
    table (values (Fin.append c d)) a =
      table (values c) (fun j => a (j.castAdd n)) ++ table (values d) (fun j => a (j.natAdd m)) := by
  unfold table
  rw [List.ofFn_add]
  have he (i : Fin m) : i.castLE (Nat.le_add_right m n) = i.castAdd n := rfl
  simp only [values, he, Fin.append_left, Fin.append_right]

private def annihilates {n : ℕ} (c : Fin n → Character D) (f : D → ℂ) : Prop :=
  ∀ a, diffs (table (values c) a) f = fun _ => 0

private theorem join_kill {m n : ℕ} (c : Fin m → Character D) (d : Fin n → Character D)
    (f : D → ℂ) (hf : annihilates c f ∨ annihilates d f) :
    annihilates (Fin.append c d) f := by
  intro a
  rw [table_join]
  have he (l l' : List (D × ℂ)) : diffs (l ++ l') f = diffs l' (diffs l f) :=
    List.foldl_append
  rw [he]
  rcases hf with h | h
  · rw [h, zero_diffs]
  · rw [commute_all, h, zero_diffs]

private theorem repeat_table {n : ℕ} (c : Fin n → Character D) (k : ℕ) :
    ∃ (t : ℕ) (η : Fin t → Character D), t = k*n ∧
      ∀ a : Fin t → D, ∃ l : List (Fin n → D), l.length = k ∧
        ∀ f : D → ℂ, diffs (table (values η) a) f =
          l.foldl (fun g z => diffs (table (values c) z) g) f := by
  induction k with
  | zero =>
    refine ⟨0, Fin.elim0, by simp, fun _ => ⟨[], rfl, fun f => ?_⟩⟩
    simp [diffs,table]
  | succ k ih =>
    obtain ⟨t, η, ht, hs⟩ := ih
    refine ⟨n+t, Fin.append c η, by rw [ht, Nat.succ_mul, Nat.add_comm], fun a => ?_⟩
    obtain ⟨l, hl, he⟩ := hs (fun j => a (j.natAdd n))
    refine ⟨(fun j => a (j.castAdd t)) :: l, by simp [hl], fun f => ?_⟩
    rw [table_join, List.foldl_cons, ← he]
    exact List.foldl_append

omit [Fintype I] in
private theorem sum_diffs (l : List (D × ℂ)) (g : I → D → ℂ) (s : Finset I) :
    diffs l (fun z => ∑ i ∈ s, g i z) = fun z => ∑ i ∈ s, diffs l (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_diffs]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add_diffs, ih]

omit [Fintype I] in
private theorem collect (size : I → ℕ) (η : ∀ i, Fin (size i) → Character D) (s : Finset I) :
    ∃ (t : ℕ) (δ : Fin t → Character D), t = ∑ i ∈ s, size i ∧
      ∀ i ∈ s, ∀ f : D → ℂ, annihilates (η i) f → annihilates δ f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Fin.elim0,by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t,δ,ht,hδ⟩ := ih
    refine ⟨size i + t, Fin.append (η i) δ, by rw [Finset.sum_insert hi,ht], ?_⟩
    intro j hj f hf
    apply join_kill
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl hf
    · exact Or.inr (hδ _ hj _ hf)

end Tables

section Application

private theorem pair_map {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (g : A →ₗ[ℂ] B) (v : X →₀ ℂ) (f : X → A) :
    g (pairing v f) = pairing v (fun x => g (f x)) := g.map_finsupp_linearCombination v

omit [Fintype Q] [Fintype I] [IsDomain R] in
private theorem cleared (F : X → L) (i : I) (p : R) (Y : X → R)
    (hf : equations θ χ m rhs (IsScalarTower.toAlgHom ℂ R L) i F)
    (hy : ∀ a, algebraMap R L (Y a) = algebraMap R L p * F a)
    (q : Q) (j : Fin (b q)) (a : Fin (s i q) → Grid (r q)) (z : Grid (r q)) :
    diffs (table (fun l u => (χ i q l (Multiplicative.ofAdd u) : R)) a)
      (fun v => pairing (θ q j v) Y) z = 0 := by
  let φ := IsScalarTower.toAlgHom ℂ R L
  have hp (v : X →₀ ℂ) : algebraMap R L (pairing v Y) = algebraMap R L p * pairing v F := by
    have hh := pair_map φ.toLinearMap v Y
    change algebraMap R L (pairing v Y) = pairing v (fun x => algebraMap R L (Y x)) at hh
    simp_rw [hy] at hh
    exact hh.trans (pair_map (LinearMap.mulLeft ℂ (algebraMap R L p)) v F).symm
  apply IsFractionRing.injective R L
  rw [map_zero, mapTable]
  simp only [hp]
  rw [mul_diffs]
  exact mul_eq_zero_of_right _ (hf.1 q j a z)

omit [Fintype Q] [Fintype I] [IsDomain R] in
private theorem series_bound (F : X → L) (i : I) (p : R) (Y : X → R)
    (hf : equations θ χ m rhs (IsScalarTower.toAlgHom ℂ R L) i F)
    (hy : ∀ a, algebraMap R L (Y a) = algebraMap R L p * F a)
    (u : R) (γ : R →ₐ[ℂ] PowerSeries ℂ) (k : ℕ) (q : Q) (j : Fin (b q))
    (l : List (Fin (s i q) → Grid (r q))) (hl : k < l.length) :
    l.foldl (fun g a => diffs (table (fun t v => PowerSeries.constantCoeff
      (γ (χ i q t (Multiplicative.ofAdd v) : R))) a) g)
      (fun v => pairing (θ q j v) (fun x => PowerSeries.coeff k (γ (u * Y x)))) = fun _ => 0 := by
  let c := fun (t : Fin (s i q)) (v : Grid (r q)) => γ (χ i q t (Multiplicative.ofAdd v) : R)
  let f := fun v => γ (u * pairing (θ q j v) Y)
  have hs (a : Fin (s i q) → Grid (r q)) (z : Grid (r q)) : diffs (table c a) f z = 0 := by
    have hh := congrArg γ (cleared θ χ m rhs F i p Y hf hy q j a z)
    rw [map_zero] at hh
    have he := mapTable γ.toRingHom (fun t v => (χ i q t (Multiplicative.ofAdd v) : R)) a
      (fun v => pairing (θ q j v) Y) z
    have hz : diffs (table c a) (fun v => γ (pairing (θ q j v) Y)) z = 0 := he.symm.trans hh
    unfold f
    simp only [map_mul]
    rw [mul_diffs]
    exact mul_eq_zero_of_right _ hz
  let T := (PowerSeries.coeff k (R := ℂ)).comp (γ.toLinearMap.comp (LinearMap.mulLeft ℂ u))
  have he : (fun v => pairing (θ q j v) (fun x => PowerSeries.coeff k (γ (u * Y x)))) =
      fun v => PowerSeries.coeff k (f v) := funext fun v => (pair_map T (θ q j v) Y).symm
  rw [he]
  exact order_bound c f hs k l hl

private theorem pairing_sum (v : X →₀ ℂ) (f : I → X → ℂ) :
    pairing v (fun x => ∑ i, f i x) = ∑ i, pairing v (f i) := by
  simp only [pairing, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_comm

end Application

theorem continuation
    (hspan : spans θ) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hx : ∀ (x : Ω) j, x.val j ≠ 0)
    (hev : ∀ (x : Ω) (v : Grid d) (c : ℂ),
      ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j)
    (hsol : ∀ i x f, equations θ χ m rhs (ev x) i f ↔ f = E i x) :
    ∃ F : I → X → L,
      (∀ i f, equations θ χ m rhs (IsScalarTower.toAlgHom ℂ R L) i f ↔ f = F i) ∧
      Module.Finite R (Submodule.span R (Set.range fun p : I × X => F p.1 p.2)) ∧
      ∀ x₀ : Ω, ∃ (p : R) (Y : I → X → R),
        p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
        (∀ i a, algebraMap R L (Y i a) = algebraMap R L p * F i a) ∧
        (∀ (x : Ω) i a, ev x (Y i a) = ev x p * E i x a) ∧
        (∀ (u : R) (γ : R →ₐ[ℂ] PowerSeries ℂ) (k : ℕ) (i : I),
          jetBound θ χ γ i k (fun a => PowerSeries.coeff k (γ (u * Y i a)))) ∧
        ∀ (γ : R →ₐ[ℂ] PowerSeries ℂ) (k : ℕ) (q : Q),
          ∃ (t : ℕ) (η : Fin t → (Multiplicative (Grid (r q)) →* ℂˣ)),
            t = ∑ i, (k+1) * s i q ∧
            ∀ (c : I → R) j a z,
              block (fun l u => (η l (Multiplicative.ofAdd u) : ℂ)) a
                (fun v => pairing (θ q j v)
                  (fun x => ∑ i, PowerSeries.coeff k (γ (c i * Y i x)))) z = 0 := by
  choose F hF hfg hclear using member θ χ m rhs e Ω ev E L hspan ho hne hx hev hsol
  refine ⟨F, hF, family_finite F hfg, ?_⟩
  intro x₀
  obtain ⟨p, Y, hp, hp₀, hy, he⟩ := clear_family Ω ev E F x₀ (fun i => hclear i x₀)
  have hs := fun i => series_bound θ χ m rhs (F i) i p (Y i) ((hF i _).mpr rfl) (hy i)
  refine ⟨p, Y, hp, hp₀, hy, he, ?_, ?_⟩
  · intro u γ k i q j a z
    exact congrFun (hs i u γ k q j (List.ofFn a) (by simp)) z
  intro γ k q
  let φ := PowerSeries.constantCoeff.comp γ.toRingHom
  let c : ∀ i, Fin (s i q) → Character (Grid (r q)) := fun i j =>
    (Units.map φ.toMonoidHom).comp (χ i q j)
  choose size η hsize hrepeat using fun i => repeat_table (c i) (k+1)
  obtain ⟨t, δ, ht, hδ⟩ := collect size η Finset.univ
  refine ⟨t, δ, ht.trans (Finset.sum_congr rfl fun i _ => hsize i), ?_⟩
  intro u j a z
  let g := fun i x => PowerSeries.coeff k (γ (u i * Y i x))
  let f := fun i v => pairing (θ q j v) (g i)
  have hkill (i : I) : annihilates δ (f i) := by
    apply hδ i (Finset.mem_univ _)
    intro a'
    obtain ⟨l, hl, heq⟩ := hrepeat i a'
    rw [heq]
    exact hs i (u i) γ k q j l (by omega)
  have heq : (fun v => pairing (θ q j v) (fun x => ∑ i, g i x)) =
      fun v => ∑ i, f i v := funext fun v => pairing_sum (θ q j v) g
  change diffs (table (values δ) a) (fun v => pairing (θ q j v) (fun x => ∑ i, g i x)) z = 0
  rw [heq, sum_diffs]
  exact Finset.sum_eq_zero (fun i _ => congrFun (hkill i a) z)

end Fraction
end Liuxiv.CompactTestFamilyContinuation
end

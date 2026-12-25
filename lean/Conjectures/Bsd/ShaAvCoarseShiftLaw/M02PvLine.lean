import Conjectures.Bsd.ClosureShaAvCoarseV1

/-!
Projective variety, line bundle, pullback, regular map, and standard-law
lemmas wired directly onto Conjectures.Bsd.ShaAvCoarseV1.SAV with zero
duplicate FQNs.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/PV/{Coord,Forms,Regular,Morphisms,ProdMap}.lean
  OAI/NumberTheory/ShaAV/Line/{Core,Sections,Basic,Pull,Product,Standard,StandardLine}.lean
  OAI/NumberTheory/ShaAV/AV/Group.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Filter TopologicalSpace
open MvPolynomial hiding X

section ScopedInst

instance pvFintype (X : PV) : Fintype X.ι := X.fin
instance pvLinearOrder (X : PV) : LinearOrder X.ι := X.ord
instance pvCoeSort : CoeSort PV Type := ⟨PV.pts⟩
instance avCoeSort : CoeSort AV Type := ⟨fun X => X.pts⟩
instance avAddCommGroup (X : AV) : AddCommGroup X.pts := X.add

end ScopedInst

/-! ## Basic PV coordinate and topology helpers -/

namespace PVX

variable (X : PV)

def pnhds (x : X.pts) : Filter X.pts := @nhds X.pts X.top x
def pDense (s : Set X.pts) : Prop := @Dense X.pts X.top s
def pclosure (s : Set X.pts) : Set X.pts := @closure X.pts X.top s
def aff (x : X.pts) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

lemma eval_smul {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℂ} {d : ℕ}
    (h : P.IsHomogeneous d) (c : ℂ) (u : ι → ℂ) :
    P.eval (c • u) = c ^ d * P.eval u := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

lemma normalized_unique {ι : Type} [LinearOrder ι] {u : ι → ℂ} {i j : ι}
    (h : u i = 1 ∧ ∀ k < i, u k = 0) (k : u j = 1 ∧ ∀ l < j, u l = 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
  · exact h'
  · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim

lemma normalized_ext {ι : Type} [LinearOrder ι] {u v : ι → ℂ}
    (h : PV.Normalized u) (k : PV.Normalized v)
    (e : ∀ i j, u i * v j = u j * v i) : u = v := by
  obtain ⟨i, hi, i0⟩ := h
  obtain ⟨j, hj, j0⟩ := k
  have q : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · simpa [hi, hj, j0 _ h'] using e i j
    · exact h'
    · simpa [hi, hj, i0 _ h'] using e i j
  subst j
  funext l
  simpa [hi, hj] using e l i

@[simp] lemma coord_lead (x : X.pts) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

lemma coord_before (x : X.pts) {i : X.ι} (h : i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

lemma var_lead_ne (x : X.pts) : X.var (X.lead x) x ≠ 0 := by
  rw [PV.var, coord_lead]
  exact one_ne_zero

lemma ext {x y : X.pts}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective (normalized_ext (X.normalized x) (X.normalized y) e)

lemma exists_smul_normalized {ι : Type} [Fintype ι] [LinearOrder ι]
    {u : ι → ℂ} (hne : u ≠ 0) :
    ∃ (v : ι → ℂ) (c : ℂ), PV.Normalized v ∧ u = c • v := by
  classical
  let s := Finset.univ.filter (fun i => u i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, by simpa [s] using hi⟩)
  let i := s.min' hs
  have hi : u i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨(u i)⁻¹ • u, u i, ⟨i, inv_mul_cancel₀ hi, fun j hj => ?_⟩, ?_⟩
  · have h : u j = 0 := not_not.mp fun hj' => hj.not_ge (s.min'_le _ (by simp [s, hj']))
    simp [h]
  · exact (smul_inv_smul₀ hi _).symm

lemma cut_smul {u : X.ι → ℂ} (hne : u ≠ 0)
    (h : ∀ (d : ℕ) (P : MvPolynomial X.ι ℂ), P.IsHomogeneous d →
      (∀ x : X.pts, P.eval (X.coord x) = 0) → P.eval u = 0) :
    ∃ (x : X.pts) (c : ℂ), u = c • X.coord x := by
  obtain ⟨v, c, hv, rfl⟩ := exists_smul_normalized hne
  have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul _ _)
  obtain ⟨x, rfl⟩ := X.cut hv fun d P hP hvan => by
    have he := h d P hP hvan
    rw [eval_smul hP] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)
  exact ⟨x, c, rfl⟩

/-! ## Forms -/

variable {d e : ℕ} {f g : X.pts → ℂ}

lemma ev_apply (p : MvPolynomial X.ι ℂ) (x : X.pts) :
    X.ev p x = p.eval (X.coord x) := by
  rw [PV.ev, AlgHom.pi_apply, aeval_eq_eval]

lemma ev_X (i : X.ι) : X.ev (MvPolynomial.X i) = X.var i :=
  funext fun x => by rw [ev_apply, eval_X]

lemma mem_forms :
    f ∈ X.forms d ↔ ∃ p : MvPolynomial X.ι ℂ, p.IsHomogeneous d ∧ X.ev p = f :=
  Submodule.mem_map

lemma ev_mem {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) :
    X.ev p ∈ X.forms d :=
  (mem_forms X).mpr ⟨p, hp, rfl⟩

lemma var_mem (i : X.ι) : X.var i ∈ X.forms 1 :=
  (mem_forms X).mpr ⟨_, isHomogeneous_X ℂ i, ev_X X i⟩

lemma forms_zero : X.forms 0 = 1 := by
  rw [PV.forms, homogeneousSubmodule_zero, Submodule.map_one]

lemma forms_one : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
  rw [PV.forms, homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun v : X.ι → X.pts → ℂ => Submodule.span ℂ (Set.range v)) (funext (ev_X X))

lemma const_mem (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c, rfl⟩

lemma one_mem : (1 : X.pts → ℂ) ∈ X.forms 0 := const_mem X 1

lemma forms_pow (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  rw [PV.forms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl

lemma forms_mul (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := by
  rw [← forms_pow X d, ← forms_pow X e, ← pow_add, forms_pow]

lemma mul_mem (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    f * g ∈ X.forms (d + e) := by
  rw [← forms_mul]
  exact Submodule.mul_mem_mul hf hg

lemma pow_mem (hf : f ∈ X.forms d) (n : ℕ) : f ^ n ∈ X.forms (d * n) := by
  rw [← forms_pow, pow_mul, forms_pow]
  exact Submodule.pow_mem_pow _ hf n

instance formsFinite (d : ℕ) : Module.Finite ℂ (X.forms d) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg _ _ _).map _)

lemma form_induction {P : ℕ → (X.pts → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var : ∀ i, P 1 (X.var i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.forms d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero, Submodule.mem_one] at hf
    obtain ⟨c, rfl⟩ := hf
    exact const c
  | succ d ih =>
    rw [← forms_mul X d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [forms_one] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact var i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-! ## Topology and regular functions -/

lemma basic_opens :
    @IsTopologicalBasis X.pts X.top
      {s : Set X.pts | ∃ d f, f ∈ X.forms d ∧ s = Function.support f} := by
  letI := X.top
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨0, 1, one_mem X, Set.ext (by simp)⟩
  · rintro - ⟨d, f, hf, rfl⟩ - ⟨e, g, hg, rfl⟩
    exact ⟨_, _, mul_mem X hf hg, Set.ext (by simp)⟩

lemma mem_pnhds {x : X.pts} {s : Set X.pts} :
    s ∈ pnhds X x ↔ ∃ d f, f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  letI := X.top
  change s ∈ nhds x ↔ _
  constructor
  · intro h
    obtain ⟨_, ⟨d, f, hf, rfl⟩, hx, hsub⟩ := (basic_opens X).mem_nhds_iff.mp h
    exact ⟨d, f, hf, hx, hsub⟩
  · rintro ⟨d, f, hf, hx, hsub⟩
    exact (basic_opens X).mem_nhds_iff.mpr ⟨_, ⟨d, f, hf, rfl⟩, hx, hsub⟩

lemma isOpen_support (hf : f ∈ X.forms d) : X.IsOpen (Function.support f) :=
  letI := X.top
  (basic_opens X).isOpen ⟨_, _, hf, rfl⟩

lemma isClosed_zero (hf : f ∈ X.forms d) : X.IsClosed {x | f x = 0} :=
  letI := X.top
  ⟨isOpen_support X hf⟩

lemma eventually_ne_zero (hf : f ∈ X.forms d) {x : X.pts} (hx : f x ≠ 0) :
    ∀ᶠ y in pnhds X x, f y ≠ 0 := by
  letI := X.top
  exact (isOpen_support X hf).mem_nhds hx

lemma isClosed_iff {s : Set X.pts} :
    X.IsClosed s ↔ ∀ x, (∀ d f, f ∈ X.forms d → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s := by
  letI := X.top
  constructor
  · intro hs x hx
    by_contra hn
    obtain ⟨d, f, hf, hfx, hsub⟩ := (mem_pnhds X).mp (hs.isOpen_compl.mem_nhds hn)
    refine hfx (hx d f hf (fun y hy => not_not.mp fun h => ?_))
    exact hsub h hy
  · intro hs
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hn => ?_⟩
    by_contra h
    refine hn (hs x fun d f hf hvan => not_not.mp fun hx => ?_)
    exact h ((mem_pnhds X).mpr ⟨d, f, hf, hx, fun y hy hys => hy (hvan y hys)⟩)

lemma regAt_const {x : X.pts} (c : ℂ) : X.RegAt x (fun _ => c) :=
  ⟨0, 1, one_mem X, one_ne_zero, by rw [one_mul]; exact const_mem X c⟩

lemma regAt_zero {x : X.pts} : X.RegAt x 0 := regAt_const X 0
lemma regAt_one {x : X.pts} : X.RegAt x 1 := regAt_const X 1

lemma regAt_add {x : X.pts} (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f + g) := by
  obtain ⟨d, a, ha, hax, haf⟩ := h
  obtain ⟨e, b, hb, hbx, hbg⟩ := k
  refine ⟨_, _, mul_mem X ha hb, mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ (mul_mem X haf hb) (mul_mem X ha hbg)

lemma regAt_neg {x : X.pts} (h : X.RegAt x f) : X.RegAt x (-f) := by
  obtain ⟨d, a, ha, hax, haf⟩ := h
  exact ⟨d, a, ha, hax, by rw [mul_neg]; exact Submodule.neg_mem _ haf⟩

lemma regAt_mul {x : X.pts} (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f * g) := by
  obtain ⟨d, a, ha, hax, haf⟩ := h
  obtain ⟨e, b, hb, hbx, hbg⟩ := k
  refine ⟨_, _, mul_mem X ha hb, mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]
  exact mul_mem X haf hbg

lemma regAt_pow {x : X.pts} (h : X.RegAt x f) (n : ℕ) : X.RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact regAt_one X
  | succ n ih => rw [pow_succ]; exact regAt_mul X ih h

lemma regAt_eventually {x : X.pts} (h : X.RegAt x f) :
    ∀ᶠ y in pnhds X x, X.RegAt y f := by
  obtain ⟨d, a, ha, hax, haf⟩ := h
  exact (eventually_ne_zero X ha hax).mono fun y hy => ⟨d, a, ha, hy, haf⟩

lemma regAt_eventually_ne {x : X.pts} (h : X.RegAt x f) (hx : f x ≠ 0) :
    ∀ᶠ y in pnhds X x, f y ≠ 0 := by
  obtain ⟨_d, a, _ha, hax, haf⟩ := h
  exact (eventually_ne_zero X haf (mul_ne_zero hax hx)).mono fun y hy =>
    (mul_ne_zero_iff.mp hy).2

lemma regAt_of_fraction {x : X.pts} {a b : X.pts → ℂ} (ha : a ∈ X.forms d) (hb : b ∈ X.forms d)
    (hx : b x ≠ 0) (h : ∀ᶠ y in pnhds X x, b y * f y = a y) : X.RegAt x f := by
  obtain ⟨e, c, hc, hcx, hsub⟩ := (mem_pnhds X).mp h
  refine ⟨_, _, mul_mem X hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]
  exact mul_mem X hc ha

lemma regAt_div {x : X.pts} (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) :=
  regAt_of_fraction X hf hg hx ((eventually_ne_zero X hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

lemma regAt_congr {x : X.pts} (h : X.RegAt x f) (k : f =ᶠ[pnhds X x] g) : X.RegAt x g := by
  obtain ⟨_d, a, ha, hax, haf⟩ := h
  exact regAt_of_fraction X haf ha hax (k.mono fun y hy => by rw [← hy]; rfl)

lemma regAt_inv {x : X.pts} (h : X.RegAt x f) (hx : f x ≠ 0) : X.RegAt x f⁻¹ := by
  have hev := regAt_eventually_ne X h hx
  obtain ⟨_d, a, ha, hax, haf⟩ := h
  refine regAt_of_fraction X ha haf (mul_ne_zero hax hx) (hev.mono fun y hy => ?_)
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hy, mul_one]

lemma regAt_div' {x : X.pts} (h : X.RegAt x f) (k : X.RegAt x g) (hx : g x ≠ 0) :
    X.RegAt x (f / g) := by
  rw [div_eq_mul_inv]
  exact regAt_mul X h (regAt_inv X k hx)

/-! ## Morphisms -/

def Presents (X Y : PV) (φ : X.pts → Y.pts) (d : ℕ) (g : X.pts → ℂ) : Prop :=
  ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d

lemma Presents.pull {X Y : PV} {φ : X.pts → Y.pts} {d : ℕ} {g : X.pts → ℂ}
    (h : Presents X Y φ d g) {n : ℕ} {f : Y.pts → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine form_induction Y (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d * n))
    ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact const_mem X c
  · intro i; rw [pow_one, mul_one]; exact h i
  · intro n
    change g ^ n * 0 ∈ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro n f f' h1 h2
    change g ^ n * ((f ∘ φ) + (f' ∘ φ)) ∈ _
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro n m f f' h1 h2
    change g ^ (n + m) * ((f ∘ φ) * (f' ∘ φ)) ∈ _
    rw [pow_add, mul_mul_mul_comm, Nat.mul_add]
    exact mul_mem X h1 h2

lemma reg_id (X : PV) : X.Reg X id := by
  intro x
  refine ⟨1, 1, one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact var_mem X _

lemma reg_const (X Y : PV) (y : Y.pts) : X.Reg Y (fun _ => y) := by
  intro x
  refine ⟨0, 1, one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact const_mem X _

lemma reg_comp {X Y Z : PV} {φ : X.pts → Y.pts} {ψ : Y.pts → Z.pts}
    (k : Y.Reg Z ψ) (h : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d, g, hx, hg⟩ := h x
  obtain ⟨e, t, hy, ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact Presents.pull hg (ht i)

lemma reg_tendsto {X Y : PV} {φ : X.pts → Y.pts} (h : X.Reg Y φ) (x : X.pts) :
    Tendsto φ (pnhds X x) (pnhds Y (φ x)) := by
  obtain ⟨d, g, hx, hg⟩ := h x
  refine tendsto_def.mpr fun s hs => (mem_pnhds X).mpr ?_
  obtain ⟨n, f, hf, hfx, hsub⟩ := (mem_pnhds Y).mp hs
  exact ⟨_, _, Presents.pull hg hf, mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

lemma regAt_comp {X Y : PV} {φ : X.pts → Y.pts} {x : X.pts} {f : Y.pts → ℂ}
    (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) : X.RegAt x (f ∘ φ) := by
  obtain ⟨d, g, hx, hg⟩ := h x
  obtain ⟨n, b, hb, hbx, hbf⟩ := k
  refine ⟨_, _, Presents.pull hg hb, mul_ne_zero (pow_ne_zero _ hx) hbx, ?_⟩
  rw [mul_assoc]
  exact Presents.pull hg hbf

lemma reg_fst (X Y : PV) : (X.prod Y).Reg X Prod.fst := by
  intro z
  refine ⟨1, Y.var (Y.lead z.2) ∘ Prod.snd, ?_, fun i => ?_⟩
  · change Y.coord z.2 (Y.lead z.2) ≠ 0; simp
  · rw [mul_comm]; exact var_mem (X.prod Y) (toLex (i, Y.lead z.2))

lemma reg_snd (X Y : PV) : (X.prod Y).Reg Y Prod.snd := by
  intro z
  refine ⟨1, X.var (X.lead z.1) ∘ Prod.fst, ?_, fun i => ?_⟩
  · change X.coord z.1 (X.lead z.1) ≠ 0; simp
  · exact var_mem (X.prod Y) (toLex (X.lead z.1, i))

lemma reg_pair {X Y Z : PV} {φ : Z.pts → X.pts} {ψ : Z.pts → Y.pts}
    (h : Z.Reg X φ) (k : Z.Reg Y ψ) : Z.Reg (X.prod Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d, g, hx, hg⟩ := h z
  obtain ⟨e, t, kx, ht⟩ := k z
  refine ⟨d + e, g * t, mul_ne_zero hx kx, fun ij => ?_⟩
  change g * t * ((X.var (ofLex ij).1 ∘ φ) * (Y.var (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact mul_mem Z (hg _) (ht _)

lemma reg_add {Y : PV} {X : AV} {f g : Y.pts → X.pts}
    (hf : Y.Reg X.toPV f) (hg : Y.Reg X.toPV g) : Y.Reg X.toPV (f + g) :=
  reg_comp (X := Y) (Y := X.toPV.prod X.toPV) (Z := X.toPV) X.reg_add (reg_pair hf hg)

lemma reg_neg {Y : PV} {X : AV} {f : Y.pts → X.pts}
    (hf : Y.Reg X.toPV f) : Y.Reg X.toPV (-f) :=
  reg_comp (X := Y) (Y := X.toPV) (Z := X.toPV) X.reg_neg hf

lemma reg_sub {Y : PV} {X : AV} {f g : Y.pts → X.pts}
    (hf : Y.Reg X.toPV f) (hg : Y.Reg X.toPV g) : Y.Reg X.toPV (f - g) := by
  rw [sub_eq_add_neg]
  exact reg_add hf (reg_neg hg)

def avMaps (X : AV) (Y : PV) : AddSubgroup (Y.pts → X.pts) :=
  { carrier := {f | Y.Reg X.toPV f}, add_mem' := reg_add, neg_mem' := reg_neg, zero_mem' := reg_const Y X.toPV 0 }

lemma reg_nsmul {Y : PV} {X : AV} {f : Y.pts → X.pts}
    (hf : Y.Reg X.toPV f) (n : ℕ) : Y.Reg X.toPV (n • f) :=
  (avMaps X Y).nsmul_mem hf n

lemma reg_zsmul {Y : PV} {X : AV} {f : Y.pts → X.pts}
    (hf : Y.Reg X.toPV f) (n : ℤ) : Y.Reg X.toPV (n • f) :=
  (avMaps X Y).zsmul_mem hf n

lemma av_reg_sub (X : AV) : (X.toPV.prod X.toPV).Reg X.toPV (fun z => z.1 - z.2) :=
  reg_sub (reg_fst X.toPV X.toPV) (reg_snd X.toPV X.toPV)

lemma av_reg_zsmul (X : AV) (n : ℤ) : X.toPV.Reg X.toPV (fun x => n • x) :=
  reg_zsmul (reg_id X.toPV) n

/-! ## Line bundles in pointwise frames -/

private lemma val_ne {X : PV} (u : (X.pts → ℂ)ˣ) (x : X.pts) : u.val x ≠ 0 :=
  (u.isUnit.map (Pi.evalRingHom (fun _ => ℂ) x)).ne_zero

private def regularUnits (X : PV) (x : X.pts) : Subgroup (X.pts → ℂ)ˣ where
  carrier := {u | X.RegAt x u.val}
  one_mem' := regAt_one X
  mul_mem' {_ _} hu hv := regAt_mul X hu hv
  inv_mem' {u} hu := by
    change X.RegAt x _
    rw [Units.val_inv_eq_inv_val]
    exact regAt_inv X hu (val_ne u x)

private def code (X : PV) (x : X.pts) :
    (X.pts → ℂ)ˣ →* (X.pts → ℂ)ˣ ⧸ regularUnits X x :=
  QuotientGroup.mk' _

private lemma code_eq {X : PV} (x : X.pts) (u v : (X.pts → ℂ)ˣ) :
    code X x u = code X x v ↔ X.RegAt x (u.val / v.val) := by
  unfold code
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, ← Units.val_div_eq_div_val]
  rfl

private def coherent (X : PV) :
    Subgroup (∀ x : X.pts, (X.pts → ℂ)ˣ ⧸ regularUnits X x) where
  carrier := {c | ∀ x, ∃ u, ∀ᶠ y in pnhds X x, code X y u = c y}
  one_mem' x := ⟨1, Eventually.of_forall fun y => map_one (code X y)⟩
  mul_mem' {_ _} ha hb x := by
    obtain ⟨u, hu⟩ := ha x
    obtain ⟨v, hv⟩ := hb x
    exact ⟨u * v, (hu.and hv).mono fun y ⟨hy, hy'⟩ => by
      rw [map_mul, hy, hy', Pi.mul_apply]⟩
  inv_mem' {_} ha x := by
    obtain ⟨u, hu⟩ := ha x
    exact ⟨u⁻¹, hu.mono fun y hy => by rw [map_inv, hy, Pi.inv_apply]⟩

def Line (X : PV) : Type := coherent X

instance instCommGroupLine (X : PV) : CommGroup (Line X) :=
  inferInstanceAs (CommGroup (coherent X))

namespace Line

private def val {X : PV} (L : Line X) : ∀ x : X.pts, (X.pts → ℂ)ˣ ⧸ regularUnits X x :=
  (show coherent X from L).val

def RegAt {X : PV} (L : Line X) (x : X.pts) (f : X.pts → ℂ) : Prop :=
  ∀ u, code X x u = val L x → X.RegAt x (f / u.val)

private lemma test_code {X : PV} {L : Line X} {x : X.pts} {f : X.pts → ℂ}
    {u : (X.pts → ℂ)ˣ} (hu : code X x u = val L x) :
    RegAt L x f ↔ X.RegAt x (f / u.val) := by
  refine ⟨fun h => h u hu, fun h v hv => ?_⟩
  have he : f / v.val = f / u.val * (u.val / v.val) :=
    funext fun y => (div_mul_div_cancel₀ (val_ne u y)).symm
  rw [he]
  exact regAt_mul X h ((code_eq x u v).mp (hu.trans hv.symm))

private lemma coherent_val {X : PV} (L : Line X) (x : X.pts) :
    ∃ u, ∀ᶠ y in pnhds X x, code X y u = val L y :=
  (show coherent X from L).property x

private lemma exists_code {X : PV} (L : Line X) (x : X.pts) :
    ∃ u, code X x u = val L x := by
  letI := X.top
  obtain ⟨u, h⟩ := coherent_val L x
  exact ⟨u, Filter.Eventually.self_of_nhds (p := fun y => code X y u = val L y) h⟩

lemma exists_frame {X : PV} (L : Line X) (x : X.pts) :
    ∃ f, RegAt L x f ∧ f x ≠ 0 := by
  obtain ⟨u, h⟩ := exists_code L x
  refine ⟨u.val, (test_code h).mpr ?_, val_ne u x⟩
  rw [u.isUnit.div_self]
  exact regAt_one X

lemma regAt_one {X : PV} {x : X.pts} {f : X.pts → ℂ} :
    RegAt (1 : Line X) x f ↔ X.RegAt x f := by
  have h : code X x 1 = val (1 : Line X) x := map_one (code X x)
  rw [test_code h, Units.val_one, div_one]

lemma RegAt.congr {X : PV} {L : Line X} {x : X.pts} {f g : X.pts → ℂ}
    (hf : RegAt L x f) (he : f =ᶠ[pnhds X x] g) : RegAt L x g :=
  fun u hu => regAt_congr X (hf u hu) (he.div (EventuallyEq.refl _ _))

lemma RegAt.eventually {X : PV} {L : Line X} {x : X.pts} {f : X.pts → ℂ}
    (hf : RegAt L x f) : ∀ᶠ y in pnhds X x, RegAt L y f := by
  letI := X.top
  obtain ⟨u, h⟩ := coherent_val L x
  have h0 : code X x u = val L x := Filter.Eventually.self_of_nhds (p := fun y => code X y u = val L y) h
  exact (h.and (regAt_eventually X (hf u h0))).mono fun y ⟨hu, hfy⟩ =>
    (test_code hu).mpr hfy

lemma RegAt.nz {X : PV} {L : Line X} {x : X.pts} {f : X.pts → ℂ}
    (hf : RegAt L x f) (hne : f x ≠ 0) : ∀ᶠ y in pnhds X x, f y ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_code L x
  exact (regAt_eventually_ne X (hf u hu) (div_ne_zero hne (val_ne u x))).mono
    fun _ hy => (div_ne_zero_iff.mp hy).1

lemma RegAt.zero {X : PV} (L : Line X) (x : X.pts) : RegAt L x 0 := by
  intro u _
  rw [show (0 : X.pts → ℂ) / u.val = 0 from funext fun _ => zero_div _]
  exact regAt_zero X

lemma RegAt.add {X : PV} {L : Line X} {x : X.pts} {f g : X.pts → ℂ}
    (hf : RegAt L x f) (hg : RegAt L x g) : RegAt L x (f + g) := by
  intro u hu
  rw [show (f + g) / u.val = f / u.val + g / u.val from funext fun _ => add_div _ _ _]
  exact regAt_add X (hf u hu) (hg u hu)

lemma RegAt.mul {X : PV} {L M : Line X} {x : X.pts} {f g : X.pts → ℂ}
    (hf : RegAt L x f) (hg : RegAt M x g) : RegAt (L * M) x (f * g) := by
  obtain ⟨u, hu⟩ := exists_code L x
  obtain ⟨v, hv⟩ := exists_code M x
  have h : code X x (u * v) = val (L * M) x := by rw [map_mul, hu, hv]; rfl
  rw [test_code h, Units.val_mul, mul_div_mul_comm]
  exact regAt_mul X (hf u hu) (hg v hv)

lemma RegAt.inv {X : PV} {L : Line X} {x : X.pts} {f : X.pts → ℂ}
    (hf : RegAt L x f) (hne : f x ≠ 0) : RegAt (L⁻¹) x f⁻¹ := by
  obtain ⟨u, hu⟩ := exists_code L x
  have h : code X x u⁻¹ = val (L⁻¹) x := by rw [map_inv, hu]; rfl
  rw [test_code h, Units.val_inv_eq_inv_val, ← inv_div']
  exact regAt_inv X (hf u hu) (div_ne_zero hne (val_ne u x))

lemma RegAt.one (X : PV) (x : X.pts) : RegAt (1 : Line X) x 1 :=
  regAt_one.mpr (PVX.regAt_one X)

lemma RegAt.const (X : PV) (x : X.pts) (c : ℂ) : RegAt (1 : Line X) x (fun _ => c) :=
  regAt_one.mpr (regAt_const X c)

lemma RegAt.smul {X : PV} {L : Line X} {x : X.pts} {f : X.pts → ℂ}
    (hf : RegAt L x f) (c : ℂ) : RegAt L x (c • f) := by
  have hm := (RegAt.const X x c).mul hf
  rw [one_mul] at hm
  exact hm

lemma RegAt.div {X : PV} {L M : Line X} {x : X.pts} {f g : X.pts → ℂ}
    (hf : RegAt L x f) (hg : RegAt M x g) (hne : g x ≠ 0) :
    RegAt (L / M) x (f / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

lemma RegAt.pow {X : PV} {L : Line X} {x : X.pts} {f : X.pts → ℂ}
    (hf : RegAt L x f) (n : ℕ) : RegAt (L ^ n) x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact RegAt.one X x
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

lemma RegAt.mul_iff {X : PV} {L M : Line X} {x : X.pts} {f g : X.pts → ℂ}
    (hg : RegAt M x g) (hne : g x ≠ 0) :
    RegAt (L * M) x (f * g) ↔ RegAt L x f := by
  refine ⟨fun h => ?_, fun h => h.mul hg⟩
  have h' := h.div hg hne
  rw [mul_div_cancel_right] at h'
  exact h'.congr ((hg.nz hne).mono fun _ hy => mul_div_cancel_right₀ _ hy)

lemma RegAt.test {X : PV} {L : Line X} {x : X.pts} {f g : X.pts → ℂ}
    (hg : RegAt L x g) (hne : g x ≠ 0) :
    RegAt L x f ↔ X.RegAt x (f / g) := by
  have h' : RegAt (L / L) x (f / g) ↔ RegAt L x f := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (hg.inv hne).mul_iff (inv_ne_zero hne)
  rw [← h', div_self', regAt_one]

private lemma patch {X : PV} {x : X.pts} {f : X.pts → ℂ}
    (h : ∀ᶠ y in pnhds X x, f y ≠ 0) :
    ∃ u : (X.pts → ℂ)ˣ, f =ᶠ[pnhds X x] u.val := by
  classical
  let g y := if f y = 0 then 1 else f y
  have hg y : g y ≠ 0 := by by_cases e : f y = 0 <;> simp [g, e]
  let u := Units.mkOfMulEqOne g g⁻¹ (funext fun y => mul_inv_cancel₀ (hg y))
  exact ⟨u, h.mono fun _ hy => (if_neg hy).symm⟩

private lemma regAt_unit {X : PV} {L : Line X} {x : X.pts} (u : (X.pts → ℂ)ˣ) :
    RegAt L x u.val ↔ code X x u = val L x := by
  obtain ⟨v, hv⟩ := exists_code L x
  rw [test_code hv, ← code_eq, hv]

lemma ext {X : PV} {L M : Line X}
    (h : ∀ x, ∃ f, RegAt L x f ∧ RegAt M x f ∧ f x ≠ 0) : L = M := by
  apply Subtype.ext
  change val L = val M
  funext x
  obtain ⟨f, hf, hf', hne⟩ := h x
  obtain ⟨u, hu⟩ := patch (hf.nz hne)
  rw [← (regAt_unit u).mp (hf.congr hu), ← (regAt_unit u).mp (hf'.congr hu)]

lemma exists_line {X : PV} (t : X.pts → X.pts → ℂ)
    (hne : ∀ x, ∀ᶠ y in pnhds X x, t x y ≠ 0)
    (h : ∀ x, ∀ᶠ y in pnhds X x, X.RegAt y (t x / t y)) :
    ∃ L : Line X, ∀ x, RegAt L x (t x) := by
  letI := X.top
  choose u hu using fun x => patch (hne x)
  let c (x : X.pts) := code X x (u x)
  have hc : c ∈ coherent X := by
    intro x
    refine ⟨u x, ?_⟩
    filter_upwards [h x, (eventually_eventually_nhds.mpr (show t x =ᶠ[nhds x] (u x).val from hu x))] with y hy he
    exact (code_eq y (u x) (u y)).mpr (regAt_congr X hy (EventuallyEq.div he (hu y)))
  let L : Line X := ⟨c, hc⟩
  have hx (x : X.pts) : RegAt L x (u x).val := (regAt_unit _).mpr rfl
  exact ⟨L, fun x => (hx x).congr (hu x).symm⟩

def Γ {X : PV} (L : Line X) : Submodule ℂ (X.pts → ℂ) :=
  { carrier := {f | ∀ x, RegAt L x f}, zero_mem' := fun x => RegAt.zero L x, add_mem' := fun hf hg x => (hf x).add (hg x), smul_mem' := fun c _ hf x => (hf x).smul c }

lemma mul_mem {X : PV} {L M : Line X} {f g : X.pts → ℂ}
    (hf : f ∈ Γ L) (hg : g ∈ Γ M) : f * g ∈ Γ (L * M) :=
  fun x => (hf x).mul (hg x)

lemma pow_mem {X : PV} {L : Line X} {f : X.pts → ℂ}
    (hf : f ∈ Γ L) (n : ℕ) : f ^ n ∈ Γ (L ^ n) :=
  fun x => (hf x).pow n

structure Unit {X : PV} (L : Line X) (f : X.pts → ℂ) : Prop where
  mem : f ∈ Γ L
  ne (x : X.pts) : f x ≠ 0

lemma Unit.one (X : PV) : Unit (1 : Line X) 1 :=
  ⟨fun x => RegAt.one X x, fun _ => one_ne_zero⟩

lemma Unit.mul {X : PV} {L M : Line X} {f g : X.pts → ℂ}
    (hf : Unit L f) (hg : Unit M g) : Unit (L * M) (f * g) :=
  ⟨mul_mem hf.mem hg.mem, fun x => mul_ne_zero (hf.ne x) (hg.ne x)⟩

lemma Unit.inv {X : PV} {L : Line X} {f : X.pts → ℂ}
    (hf : Unit L f) : Unit (L⁻¹) f⁻¹ :=
  ⟨fun x => (hf.mem x).inv (hf.ne x), fun x => inv_ne_zero (hf.ne x)⟩

lemma Unit.div {X : PV} {L M : Line X} {f g : X.pts → ℂ}
    (hf : Unit L f) (hg : Unit M g) : Unit (L / M) (f / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul hg.inv

lemma Unit.pow {X : PV} {L : Line X} {f : X.pts → ℂ}
    (hf : Unit L f) (n : ℕ) : Unit (L ^ n) (f ^ n) :=
  ⟨pow_mem hf.mem n, fun x => pow_ne_zero n (hf.ne x)⟩

lemma Unit.map {X : PV} {L M : Line X} {f g : X.pts → ℂ}
    (hf : Unit (L / M) f) (hg : g ∈ Γ M) : f * g ∈ Γ L := by
  have hm : g * f ∈ Γ (M * (L / M)) := mul_mem hg hf.mem
  rwa [mul_comm g f, mul_div_cancel] at hm

end Line

/-! ## Hyperplane bundle and pullback -/

private lemma exists_hyper (X : PV) : ∃ L : Line X, ∀ i, X.var i ∈ Line.Γ L := by
  let t (x : X.pts) := X.var (X.lead x)
  have ht x : t x ∈ X.forms 1 := var_mem X _
  obtain ⟨L, h⟩ := Line.exists_line t
    (fun x => eventually_ne_zero X (ht x) (var_lead_ne X x))
    (fun x => Eventually.of_forall fun y =>
      regAt_div X (ht x) (ht y) (var_lead_ne X y))
  exact ⟨L, fun i x => ((h x).test (var_lead_ne X x)).mpr
    (regAt_div X (var_mem X i) (ht x) (var_lead_ne X x))⟩

def hyper (X : PV) : Line X := (exists_hyper X).choose

lemma var_mem_Γ (X : PV) (i : X.ι) : X.var i ∈ Line.Γ (hyper X) :=
  (exists_hyper X).choose_spec i

lemma eq_hyper (X : PV) {L : Line X} (h : ∀ i, X.var i ∈ Line.Γ L) : L = hyper X :=
  Line.ext fun x => ⟨_, h (X.lead x) x, var_mem_Γ X _ x, var_lead_ne X x⟩

lemma regAt_hyper_pow (X : PV) {d : ℕ} {f : X.pts → ℂ} {x : X.pts} {i : X.ι}
    (hi : X.var i x ≠ 0) :
    Line.RegAt (hyper X ^ d) x f ↔ X.RegAt x (f / X.var i ^ d) :=
  ((var_mem_Γ X i x).pow d).test (pow_ne_zero _ hi)

lemma forms_le_Γ (X : PV) (d : ℕ) : X.forms d ≤ Line.Γ (hyper X ^ d) := by
  intro f hf x
  have hg : X.var (X.lead x) ^ d ∈ X.forms d := by
    simpa using pow_mem X (var_mem X (X.lead x)) d
  exact (regAt_hyper_pow X (var_lead_ne X x)).mpr
    (regAt_div X hf hg (pow_ne_zero _ (var_lead_ne X x)))

lemma full_Γ_eq {X : PV} (h : X.Full) (d : ℕ) : Line.Γ (hyper X ^ d) = X.forms d :=
  le_antisymm
    (fun f hf => h d f fun x _ hi => (regAt_hyper_pow X hi).mp (hf x))
    (forms_le_Γ X d)

private def IsPull {X Y : PV} (f : X.pts → Y.pts) (L : Line Y) (M : Line X) : Prop :=
  ∀ (x : X.pts) s, Line.RegAt L (f x) s → Line.RegAt M x (s ∘ f)

private lemma exists_isPull {X Y : PV} {f : X.pts → Y.pts} (hf : X.Reg Y f) (L : Line Y) :
    ∃ M : Line X, IsPull f L M := by
  choose t ht hne using Line.exists_frame L
  obtain ⟨M, hM⟩ := Line.exists_line (fun x => t (f x) ∘ f)
    (fun x => (reg_tendsto hf x).eventually ((ht _).nz (hne (f x))))
    (fun x => ((reg_tendsto hf x).eventually (ht (f x)).eventually).mono
      fun y hy => by
        have h1 : Y.RegAt (f y) (t (f x) / t (f y)) := ((ht _).test (hne (f y))).mp hy
        have h2 : X.RegAt y ((t (f x) / t (f y)) ∘ f) := regAt_comp (X := X) (Y := Y) (φ := f) h1 hf
        exact h2)
  exact ⟨M, fun x s hs => ((hM x).test (hne (f x))).mpr (by
    have h1 : Y.RegAt (f x) (s / t (f x)) := ((ht _).test (hne (f x))).mp hs
    have h2 : X.RegAt x ((s / t (f x)) ∘ f) := regAt_comp (X := X) (Y := Y) (φ := f) h1 hf
    exact h2)⟩

private lemma exists_pull {X Y : PV} {f : X.pts → Y.pts} (hf : X.Reg Y f) :
    ∃ e : Line Y →* Line X, ∀ L, IsPull f L (e L) := by
  choose p hp using exists_isPull hf
  have h1 : p 1 = 1 :=
    Line.ext fun x => ⟨1, hp 1 x 1 (Line.RegAt.one Y (f x)), Line.RegAt.one X x, one_ne_zero⟩
  have hm : ∀ L M : Line Y, p (L * M) = p L * p M := by
    intro L M
    refine Line.ext fun x => ?_
    obtain ⟨s, hs, hs'⟩ := Line.exists_frame L (f x)
    obtain ⟨t, ht, ht'⟩ := Line.exists_frame M (f x)
    exact ⟨(s * t) ∘ f, hp (L * M) x (s * t) (hs.mul ht),
      (hp L x s hs).mul (hp M x t ht), mul_ne_zero hs' ht'⟩
  exact ⟨{ toFun := p, map_one' := h1, map_mul' := hm }, hp⟩

def pull (X Y : PV) (f : X.pts → Y.pts) : Line Y →* Line X :=
  Classical.epsilon fun e => ∀ L, IsPull f L (e L)

lemma Line.RegAt.comp {X Y : PV} {f : X.pts → Y.pts} {L : Line Y} {s : Y.pts → ℂ} {x : X.pts}
    (hf : X.Reg Y f) (hs : Line.RegAt L (f x) s) :
    Line.RegAt (pull X Y f L) x (s ∘ f) :=
  Classical.epsilon_spec (exists_pull hf) L x s hs

lemma Line.comp_mem {X Y : PV} {f : X.pts → Y.pts} {L : Line Y} {s : Y.pts → ℂ}
    (hs : s ∈ Line.Γ L) (hf : X.Reg Y f) :
    s ∘ f ∈ Line.Γ (pull X Y f L) :=
  fun _ => Line.RegAt.comp hf (hs _)

lemma Line.Unit.comp {X Y : PV} {f : X.pts → Y.pts} {L : Line Y} {s : Y.pts → ℂ}
    (hs : Line.Unit L s) (hf : X.Reg Y f) :
    Line.Unit (pull X Y f L) (s ∘ f) :=
  ⟨Line.comp_mem hs.mem hf, fun _ => hs.ne _⟩

lemma pull_comp {X Y Z : PV} {f : X.pts → Y.pts} {g : Y.pts → Z.pts}
    (hg : Y.Reg Z g) (hf : X.Reg Y f) (L : Line Z) :
    pull X Z (g ∘ f) L = pull X Y f (pull Y Z g L) := by
  refine Line.ext fun x => ?_
  obtain ⟨s, hs, hs'⟩ := Line.exists_frame L (g (f x))
  have h1 : Line.RegAt (pull X Z (g ∘ f) L) x (s ∘ (g ∘ f)) := Line.RegAt.comp (reg_comp hg hf) hs
  have h2 : Line.RegAt (pull X Y f (pull Y Z g L)) x ((s ∘ g) ∘ f) := Line.RegAt.comp hf (Line.RegAt.comp hg hs)
  exact ⟨s ∘ (g ∘ f), h1, h2, hs'⟩

@[simp] lemma pull_id (X : PV) (L : Line X) : pull X X id L = L :=
  Line.ext fun x =>
    let ⟨_, hs, hs'⟩ := Line.exists_frame L x
    ⟨_, Line.RegAt.comp (reg_id X) hs, hs, hs'⟩

@[simp] lemma pull_const (X Y : PV) (y : Y.pts) (L : Line Y) :
    pull X Y (fun _ => y) L = 1 :=
  Line.ext fun x =>
    let ⟨s, hs, hs'⟩ := Line.exists_frame L y
    ⟨_, Line.RegAt.comp (reg_const X Y y) hs, Line.RegAt.const X x (s y), hs'⟩

lemma presents_mem_Γ {X Y : PV} {f : X.pts → Y.pts} {d : ℕ} {s : X.pts → ℂ}
    (hs : Presents X Y f d s) (hf : X.Reg Y f) :
    s ∈ Line.Γ (hyper X ^ d / pull X Y f (hyper Y)) := by
  intro x
  let i := Y.lead (f x)
  rw [← (Line.comp_mem (var_mem_Γ Y i) hf x).mul_iff (var_lead_ne Y (f x)),
    div_mul_cancel]
  exact forms_le_Γ X d (hs i) x

lemma prod_hyper (X Y : PV) :
    hyper (X.prod Y) =
      pull (X.prod Y) X Prod.fst (hyper X) * pull (X.prod Y) Y Prod.snd (hyper Y) := by
  symm
  refine eq_hyper (X.prod Y) fun i => ?_
  have h1 := Line.comp_mem (var_mem_Γ X (ofLex i).1) (reg_fst X Y)
  have h2 := Line.comp_mem (var_mem_Γ Y (ofLex i).2) (reg_snd X Y)
  exact Line.mul_mem h1 h2

lemma pull_prod_hyper {X Y Z : PV} {f : Z.pts → X.pts} {g : Z.pts → Y.pts}
    (hf : Z.Reg X f) (hg : Z.Reg Y g) :
    pull Z (X.prod Y) (fun z => (f z, g z)) (hyper (X.prod Y)) =
      pull Z X f (hyper X) * pull Z Y g (hyper Y) := by
  rw [prod_hyper, map_mul, ← pull_comp (reg_fst X Y) (reg_pair hf hg),
    ← pull_comp (reg_snd X Y) (reg_pair hf hg)]
  rfl

end PVX

/-! ## AV Standard laws and paraLine -/

namespace AVX

open PVX

variable (X : AV) [X.Standard]

lemma law_spec : (X.laws).Valid X :=
  Classical.epsilon_spec (AV.Standard.exists_laws (X := X))

lemma normer_ne_zero (n : ℤ) (x : X.pts) : X.normer n x ≠ 0 := (law_spec X).normer_ne_zero n x
lemma normer_zero (n : ℤ) : X.normer n 0 = 1 := (law_spec X).normer_zero n
lemma para_ne_zero (x y : X.pts) : X.para x y ≠ 0 := (law_spec X).para_ne_zero x y
lemma para_zero_right (x : X.pts) : X.para x 0 = 1 := (law_spec X).para_zero_right x
lemma para_zero_left (y : X.pts) : X.para 0 y = X.normer (-1) y := (law_spec X).para_zero_left y
lemma para_self (x : X.pts) : X.para x x = X.normer 2 x := (law_spec X).para_self x
lemma normer_mul (m n : ℤ) (x : X.pts) :
    X.normer (m * n) x = X.normer m (n • x) * X.normer n x ^ (m.natAbs ^ 2) :=
  (law_spec X).normer_mul m n x
lemma para_zsmul (n : ℤ) (x y : X.pts) :
    X.para (n • x) (n • y) * X.normer n x ^ 2 * X.normer n y ^ 2 =
      X.para x y ^ (n.natAbs ^ 2) * X.normer n (x + y) * X.normer n (x - y) :=
  (law_spec X).para_zsmul n x y
lemma mulPoly_homogeneous (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).IsHomogeneous (n.natAbs ^ 2) :=
  (law_spec X).mulPoly_homogeneous n i
lemma mulPoly_eval (n : ℤ) (x : X.pts) (i : X.ι) :
    (X.mulPoly n i).eval (X.coord x) = X.normer n x * X.coord (n • x) i :=
  (law_spec X).mulPoly_eval n x i
lemma addPoly_homogeneous (i j : X.ι) :
    (X.addPoly i j).IsHomogeneous 2 :=
  (law_spec X).addPoly_homogeneous i j
lemma addPoly_eval (x y : X.pts) (i j : X.ι) :
    (X.addPoly i j).eval ((X.toPV.prod X.toPV).coord (x, y)) =
      X.para x y * X.coord (x + y) i * X.coord (x - y) j :=
  (law_spec X).addPoly_eval x y i j

lemma para_act {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    X.para (X.toPV.act g x) (X.toPV.act g y) = g (X.para x y) :=
  (law_spec X).para_act g hg x y

lemma mulPoly_map {g : AutC} (hg : X.Stable g) (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).map g.toRingHom = X.mulPoly n i :=
  (law_spec X).mulPoly_map g hg n i

lemma addPoly_map {g : AutC} (hg : X.Stable g) (i j : X.ι) :
    (X.addPoly i j).map g.toRingHom = X.addPoly i j :=
  (law_spec X).addPoly_map g hg i j

private lemma form_of_poly (Y : PV) {d : ℕ} {f : Y.pts → ℂ} {p : MvPolynomial Y.ι ℂ}
    (hp : p.IsHomogeneous d) (hf : ∀ y, p.eval (Y.coord y) = f y) :
    f ∈ Y.forms d := by
  refine ⟨p, hp, funext fun y => ?_⟩
  change MvPolynomial.aeval (Y.coord y) p = _
  simpa only [MvPolynomial.aeval_eq_eval] using hf y

lemma para_mem (i j : X.ι) :
    (fun p : (X.toPV.prod X.toPV).pts =>
      X.para p.1 p.2 * X.coord (p.1 + p.2) i * X.coord (p.1 - p.2) j)
      ∈ (X.toPV.prod X.toPV).forms 2 :=
  form_of_poly _ (addPoly_homogeneous X i j) (fun p => addPoly_eval X p.1 p.2 i j)

def paraLine (X : AV) : Line (X.toPV.prod X.toPV) :=
  hyper (X.toPV.prod X.toPV) ^ 2 /
    (pull (X.toPV.prod X.toPV) X.toPV (fun p => p.1 + p.2) (hyper X.toPV) *
     pull (X.toPV.prod X.toPV) X.toPV (fun p => p.1 - p.2) (hyper X.toPV))

lemma paraLine_eq (X : AV) :
    paraLine X =
      hyper (X.toPV.prod X.toPV) ^ 2 /
        pull (X.toPV.prod X.toPV) (X.toPV.prod X.toPV)
          (fun p => (p.1 + p.2, p.1 - p.2)) (hyper (X.toPV.prod X.toPV)) := by
  rw [paraLine, pull_prod_hyper X.reg_add (av_reg_sub X)]

lemma pull_paraLine (X : AV) {S : PV} {f g : S.pts → X.pts}
    (hf : S.Reg X.toPV f) (hg : S.Reg X.toPV g) :
    pull S (X.toPV.prod X.toPV) (fun x => (f x, g x)) (paraLine X) =
      (pull S X.toPV f (hyper X.toPV) ^ 2 * pull S X.toPV g (hyper X.toPV) ^ 2) /
        (pull S X.toPV (f + g) (hyper X.toPV) * pull S X.toPV (f - g) (hyper X.toPV)) := by
  rw [paraLine, map_div, map_pow, pull_prod_hyper hf hg, mul_pow, map_mul,
    ← pull_comp X.reg_add (reg_pair hf hg), ← pull_comp (av_reg_sub X) (reg_pair hf hg)]
  rfl

lemma para_unit : Line.Unit (paraLine X) (fun p => X.para p.1 p.2) := by
  rw [paraLine_eq]
  refine ⟨presents_mem_Γ ?_ (reg_pair X.reg_add (av_reg_sub X)),
    fun p => para_ne_zero X p.1 p.2⟩
  intro i
  change (fun p : (X.toPV.prod X.toPV).pts =>
    X.para p.1 p.2 *
      (X.coord (p.1 + p.2) (ofLex i).1 * X.coord (p.1 - p.2) (ofLex i).2)) ∈ _
  simpa only [mul_assoc] using para_mem X (ofLex i).1 (ofLex i).2

lemma stable_act_add {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    X.toPV.act g (x + y) = X.toPV.act g x + X.toPV.act g y := hg.act_add x y

lemma stable_act_zero {g : AutC} (hg : X.Stable g) : X.toPV.act g 0 = 0 := by
  exact add_left_cancel (show X.toPV.act g 0 + X.toPV.act g 0 = X.toPV.act g 0 + 0 by
    rw [← hg.act_add, add_zero, add_zero])

lemma stable_act_neg {g : AutC} (hg : X.Stable g) (x : X.pts) :
    X.toPV.act g (-x) = -X.toPV.act g x :=
  eq_neg_of_add_eq_zero_left (by rw [← hg.act_add, neg_add_cancel, stable_act_zero X hg])

lemma stable_act_sub {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    X.toPV.act g (x - y) = X.toPV.act g x - X.toPV.act g y := by
  rw [sub_eq_add_neg, hg.act_add, stable_act_neg X hg, ← sub_eq_add_neg]

lemma stable_act_nsmul {g : AutC} (hg : X.Stable g) (n : ℕ) (x : X.pts) :
    X.toPV.act g (n • x) = n • X.toPV.act g x := by
  induction n with
  | zero => simpa using stable_act_zero X hg
  | succ n ih => rw [succ_nsmul, succ_nsmul, hg.act_add, ih]

end AVX

end Conjectures.Bsd.ShaAvCoarseShiftLaw

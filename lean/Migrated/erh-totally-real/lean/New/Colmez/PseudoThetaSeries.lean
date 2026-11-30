import New.Colmez.AdelicRestrictFactor
import New.Colmez.ThetaSquareClass
import New.Colmez.KeyLemmaConj
import New.Colmez.ThetaPoisson

/-!
# Pseudo-theta series

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2. A pseudo-theta series sitting on
`V₀ ⊂ V₁ ⊂ V` over a totally real field `K` is

`A(g) = ∑_{u ∈ μ² \ K^×} ∑_{x ∈ V₁ - V₀} φ'_S(g, x, u) · r_V(g) φ^S (x, u)`,   `g ∈ GL₂(𝔸_K)`,

with local coefficients `φ'_w` at the places `w` of a finite set `S`. Here the spaces are
coordinate blocks of a diagonal form: `V₀ = K^a`, `V₁ = K^(a ⊕ b)`, `V = K^((a ⊕ b) ⊕ c)`
(`a = Fin 0` is the zero subspace; the empty `V₀` is the flag `truncated = false`), and outside
`S` all local functions are standard.

* `PseudoThetaDatum`: the data; `PseudoThetaDatum.series`: the series `A`;
* `PseudoThetaDatum.outerTheta`, `PseudoThetaDatum.innerTheta`: the theta series `θ_{A,1}` on
  `V₁` and `θ_{A,0}` on `V₀` attached to the Schwartz extensions of `φ'_w(1, ·, ·)`.

The sums over `u` run over representatives of `K^× ⧸ μ²` (`Quotient.out`); the independence of
the representative for the theta series is `AdelicWeilDatum.theta_sq_mul`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Filter Complex Function

/-- The squares of the image in `K^×` of a group of units of `𝓞 K`. -/
def unitSquares (K : Type) [Field K] [NumberField K] (μ : Subgroup (𝓞 K)ˣ) : Subgroup Kˣ :=
  (μ.map (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))).map (powMonoidHom 2)

/-- The data of a pseudo-theta series sitting on `V₀ = K^a ⊂ V₁ = K^(a ⊕ b) ⊂ V = K^((a ⊕ b) ⊕ c)`
(Yuan–Zhang §6.2), standard outside the finite set `S`. -/
structure PseudoThetaDatum (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    where
  /-- the index types of the three blocks -/
  (a b c : Type)
  [fa : Fintype a]
  [fb : Fintype b]
  [fc : Fintype c]
  /-- the adelic Weil data of the three blocks -/
  𝒟a : AdelicWeilDatum K a
  𝒟b : AdelicWeilDatum K b
  𝒟c : AdelicWeilDatum K c
  hdb : ∀ w, (𝒟b.fin w).d = (𝒟a.fin w).d
  hdc : ∀ w, (𝒟c.fin w).d = (𝒟a.fin w).d
  /-- `false`: `V₀` is empty (the series is not truncated, there is no inner theta series) -/
  truncated : Bool
  /-- the exceptional finite places -/
  S : Finset (FinPlace K)
  /-- the group of units modulo whose squares `u` runs -/
  μ : Subgroup (𝓞 K)ˣ
  /-- the local coefficients `φ'_w(g, x, u)` on `GL₂(K_w) × V₁(K_w) × K_w^×` (used for `w ∈ S`) -/
  coef : ∀ w : FinPlace K,
    GL (Fin 2) (LocField w) → (a ⊕ b → LocField w) × (LocField w)ˣ → ℂ
  /-- the Schwartz extension of `φ'_w(1, ·, ·)` to `V₁(K_w) × K_w^×` -/
  ext : ∀ w : FinPlace K, simSpace K w (a ⊕ b)
  /-- its restriction to `V₀(K_w) × K_w^×` -/
  ext₀ : ∀ w : FinPlace K, simSpace K w a

namespace PseudoThetaDatum

attribute [instance] PseudoThetaDatum.fa PseudoThetaDatum.fb PseudoThetaDatum.fc

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (A : PseudoThetaDatum K)

/-- The adelic Weil datum of `V₁`. -/
def 𝒟₁ : AdelicWeilDatum K (A.a ⊕ A.b) := A.𝒟a.sum A.𝒟b A.hdb

/-- The adelic Weil datum of `V`. -/
def 𝒟V : AdelicWeilDatum K ((A.a ⊕ A.b) ⊕ A.c) := A.𝒟₁.sum A.𝒟c A.hdc

/-- Half the codimension of `V₁` in `V`. -/
def codim₁ : ℕ := Fintype.card A.c / 2

/-- Half the codimension of `V₀` in `V`. -/
def codim₀ : ℕ := (Fintype.card A.b + Fintype.card A.c) / 2

open scoped Classical in
/-- The local functions on `V₁`: the extension at the places of `S`, standard elsewhere. -/
def loc₁ : ∀ v : Place K, A.𝒟₁.space v
  | .inl w => if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b)
  | .inr v => (A.𝒟₁.real v).stdSim

open scoped Classical in
/-- The local functions on `V₀`. -/
def loc₀ : ∀ v : Place K, A.𝒟a.space v
  | .inl w => if w ∈ A.S then A.ext₀ w else stdSim K w A.a
  | .inr v => (A.𝒟a.real v).stdSim

lemma eventually_loc₁ : ∀ᶠ v in cofinite, A.loc₁ v = A.𝒟₁.std v := by
  classical
  refine (((A.S.finite_toSet).image Sum.inl).union
    (Set.finite_range (Sum.inr : InfinitePlace K → Place K))).subset ?_
  rintro (w | v) hv
  · left
    refine ⟨w, ?_, rfl⟩
    by_contra hw
    refine hv ?_
    change (if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b)) = stdSim K w (A.a ⊕ A.b)
    rw [ite_eq_right (by simpa using hw)]
  · right
    exact ⟨v, rfl⟩

lemma eventually_loc₀ : ∀ᶠ v in cofinite, A.loc₀ v = A.𝒟a.std v := by
  classical
  refine (((A.S.finite_toSet).image Sum.inl).union
    (Set.finite_range (Sum.inr : InfinitePlace K → Place K))).subset ?_
  rintro (w | v) hv
  · left
    refine ⟨w, ?_, rfl⟩
    by_contra hw
    refine hv ?_
    change (if w ∈ A.S then A.ext₀ w else stdSim K w A.a) = stdSim K w A.a
    rw [ite_eq_right (by simpa using hw)]
  · right
    exact ⟨v, rfl⟩

/-- The Schwartz function on `V₁(𝔸) × 𝔸^×` of the outer theta series. -/
def Φ₁ : A.𝒟₁.schwartz := RestrictedTensor.ptVec A.eventually_loc₁

/-- The Schwartz function on `V₀(𝔸) × 𝔸^×` of the inner theta series. -/
def Φ₀ : A.𝒟a.schwartz := RestrictedTensor.ptVec A.eventually_loc₀

/-- **The outer theta series** `θ_{A,1}(g) = ∑_u ∑_{x ∈ V₁} r_{V₁}(g) Φ₁ (x, u)`. -/
def outerTheta (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∑' q : Kˣ ⧸ unitSquares K A.μ, A.𝒟₁.theta g q.out A.Φ₁

/-- **The inner theta series** `θ_{A,0}(g) = ∑_u ∑_{x ∈ V₀} r_{V₀}(g) Φ₀ (x, u)`; it is `0` if
`V₀` is empty. -/
def innerTheta (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  if A.truncated then ∑' q : Kˣ ⧸ unitSquares K A.μ, A.𝒟a.theta g q.out A.Φ₀ else 0

/-- The points of `V₁ - V₀` (all of `V₁` if `V₀` is empty). -/
def Pts : Type := {x : A.a ⊕ A.b → K // A.truncated = true → ∃ j : A.b, x (Sum.inr j) ≠ 0}

open scoped Classical in
/-- The local factors of a term of the series: the coefficient `φ'_w(g_w, x, u)` at `w ∈ S`,
`r_V(g_v) φ⁰_v ((x, 0), u)` at the other places. -/
def termFactor (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ) :
    Place K → ℂ
  | .inl w => if w ∈ A.S then
        A.coef w (evalFiniteGL K w g) ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)
      else (((A.𝒟₁.fin w).sum (A.𝒟c.fin w) (A.hdc w)).simRepGL (evalFiniteGL K w g)
        (stdSim K w ((A.a ⊕ A.b) ⊕ A.c)) :
          ((A.a ⊕ A.b) ⊕ A.c → LocField w) × (LocField w)ˣ → ℂ)
        (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u)
  | .inr v => (((A.𝒟₁.real v).sum (A.𝒟c.real v)).simRepGL (realGL K v g)
        ((A.𝒟₁.real v).sum (A.𝒟c.real v)).stdSim : ((A.a ⊕ A.b) ⊕ A.c → ℝ) × ℝˣ → ℂ)
      (Sum.elim (fun i ↦ realEmb K v (x i)) 0, Units.map (realEmb K v).toMonoidHom u)

/-- A term of the series: `φ'_S(g, x, u) · r_V(g) φ^S (x, u)`, as a pure tensor. -/
def term (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ) : ℂ :=
  RestrictedTensor.pureTensor (X := fun _ : Place K ↦ Unit)
    (fun v _ ↦ A.termFactor g x u v) fun _ ↦ ()

/-- **The pseudo-theta series** `A(g) = ∑_{u ∈ μ² \ K^×} ∑_{x ∈ V₁ - V₀} φ'_S(g, x, u) ·
r_V(g) φ^S (x, u)`. -/
def series (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∑' q : Kˣ ⧸ unitSquares K A.μ, ∑' x : A.Pts, A.term g x.1 q.out

open scoped ComplexConjugate in
/-- **A term of the pseudo-theta series in terms of `V₁`** (the identity (6.2.1) of Yuan–Zhang,
term by term): if `V/V₁` is unramified outside `S` and at each `w ∈ S` the coefficient
`φ'_w(g_w, x, u)` is the value of `r_{V₁}(g_w)` on the extension, then
`φ'_S(g, x, u) · r_V(g) φ^S (x, u) = (∏ᶠ v, c_v(g)) · r_{V₁}(g) Φ₁ (x, u)`. -/
theorem term_eq_outer (hur : ∀ w, w ∉ A.S → (A.𝒟c.fin w).IsUnramified)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ)
    (hS : ∀ w ∈ A.S,
      A.coef w (evalFiniteGL K w g) ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u) =
        ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.ext w) :
          (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)) :
    A.term g x u = (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) *
      (A.𝒟₁.weilRep g A.Φ₁ : (∀ v : Place K, placeVar K (A.a ⊕ A.b) v) → ℂ) (ratPoint x u) := by
  classical
  rw [Φ₁, AdelicWeilDatum.weilRep_ptVec]
  refine RestrictedTensor.pureTensor_eq_finprod_mul (A.𝒟c.restrictFactor A.S g) ?_
    (A.𝒟c.finite_mulSupport_restrictFactor A.S hur g)
  rintro (w | v)
  · change (if w ∈ A.S then _ else _) = (if w ∈ A.S then (1 : ℂ) else _) *
      ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.loc₁ (.inl w)) :
        (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
        ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)
    have hloc : A.loc₁ (.inl w) = if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b) := rfl
    by_cases hw : w ∈ A.S
    · rw [ite_eq_left hw, ite_eq_left hw, one_mul, hloc, ite_eq_left hw]
      exact hS w hw
    · rw [ite_eq_right hw, ite_eq_right hw, hloc, ite_eq_right hw]
      exact WeilDatum.simRepGL_stdSim_sum_restrict (A.𝒟₁.fin w) (A.𝒟c.fin w) (A.hdc w)
        (hur w hw) _ _ _
  · exact RealWeilDatum.simRepGL_stdSim_sum_restrict' (A.𝒟₁.real v) (A.𝒟c.real v) _ _ _

/-- **The outer Schwartz function at a point of `V₀`** (the identity (6.2.1) for `V₀ ⊂ V₁`): if
`V₁/V₀` is unramified outside `S` and at each `w ∈ S` the function `r_{V₁}(g_w)` of the extension
restricts on `V₀` to `r_{V₀}(g_w)` of its restriction, then
`r_{V₁}(g) Φ₁ ((x, 0), u) = (∏ᶠ v, c_v(g)) · r_{V₀}(g) Φ₀ (x, u)` for `x ∈ V₀(K)`. -/
theorem weilRep_Φ₁_restrict (hur : ∀ w, w ∉ A.S → (A.𝒟b.fin w).IsUnramified)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a → K) (u : Kˣ)
    (hS : ∀ w ∈ A.S,
      ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.ext w) :
          (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) =
        ((A.𝒟a.fin w).simRepGL (evalFiniteGL K w g) (A.ext₀ w) :
          (A.a → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)) :
    (A.𝒟₁.weilRep g A.Φ₁ : (∀ v : Place K, placeVar K (A.a ⊕ A.b) v) → ℂ)
        (ratPoint (Sum.elim x 0) u) =
      (∏ᶠ v, A.𝒟b.restrictFactor A.S g v) *
        (A.𝒟a.weilRep g A.Φ₀ : (∀ v : Place K, placeVar K A.a v) → ℂ) (ratPoint x u) := by
  classical
  refine AdelicWeilDatum.weilRep_std_sum_restrict A.𝒟a A.𝒟b A.hdb A.S hur A.eventually_loc₁
    A.eventually_loc₀ (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun v ↦ rfl) (fun v ↦ rfl) g x u
    fun w hw ↦ ?_
  · change (if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b)) = _
    rw [ite_eq_right hw]
  · change (if w ∈ A.S then A.ext₀ w else stdSim K w A.a) = _
    rw [ite_eq_right hw]
  · have h1 : A.loc₁ (.inl w) = A.ext w := by
      change (if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b)) = _
      rw [ite_eq_left hw]
    have h0 : A.loc₀ (.inl w) = A.ext₀ w := by
      change (if w ∈ A.S then A.ext₀ w else stdSim K w A.a) = _
      rw [ite_eq_left hw]
    rw [h1, h0]
    exact hS w hw

section Sum

/-- The points of `V₁` outside `V₁ - V₀`, for a truncated series, are the points of `V₀`. -/
def complEquiv (ht : A.truncated = true) :
    (A.a → K) ≃ ↥({x : A.a ⊕ A.b → K | A.truncated = true → ∃ j : A.b, x (Sum.inr j) ≠ 0}ᶜ) where
  toFun x := ⟨Sum.elim x 0, fun h ↦ by
    obtain ⟨j, hj⟩ := h ht
    exact hj rfl⟩
  invFun x := fun i ↦ x.1 (Sum.inl i)
  left_inv x := rfl
  right_inv x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    rcases i with i | j
    · rfl
    · have hx := x.2
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_not] at hx
      obtain ⟨_, hx⟩ := hx
      exact (hx j).symm

/-- **The sum over `x ∈ V₁ - V₀` of the terms of a pseudo-theta series, for fixed `u`**
(the identity (6.2.1) of Yuan–Zhang before the sum over `u`):
`∑_{x ∈ V₁ - V₀} φ'_S(g, x, u) r_V(g) φ^S (x, u) = c_{V/V₁}(g) θ_{V₁}(g, u) -
c_{V/V₁}(g) c_{V₁/V₀}(g) θ_{V₀}(g, u)`, where `c(g) = ∏ᶠ v, c_v(g)`, for `g` at which the
coefficients at the places of `S` are given by the Weil representation on the extensions. -/
theorem tsum_term {s : A.a ⊕ A.b → Kˣ} (hrat : A.𝒟₁.IsRational s)
    (hurc : ∀ w, w ∉ A.S → (A.𝒟c.fin w).IsUnramified)
    (hurb : A.truncated = true → ∀ w, w ∉ A.S → (A.𝒟b.fin w).IsUnramified)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ)
    (hcoef : ∀ x : A.Pts, ∀ w ∈ A.S,
      A.coef w (evalFiniteGL K w g)
          ((fun i ↦ algebraMap K (LocField w) (x.1 i)), locUnit w u) =
        ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.ext w) :
          (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x.1 i)), locUnit w u))
    (hext : A.truncated = true → ∀ x : A.a → K, ∀ w ∈ A.S,
      ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.ext w) :
          (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) =
        ((A.𝒟a.fin w).simRepGL (evalFiniteGL K w g) (A.ext₀ w) :
          (A.a → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)) :
    ∑' x : A.Pts, A.term g x.1 u =
      (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) * A.𝒟₁.theta g u A.Φ₁ -
        if A.truncated = true then
          (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) * ((∏ᶠ v, A.𝒟b.restrictFactor A.S g v) *
            A.𝒟a.theta g u A.Φ₀)
        else 0 := by
  classical
  set F : (A.a ⊕ A.b → K) → ℂ := fun x ↦
    (A.𝒟₁.weilRep g A.Φ₁ : (∀ v : Place K, placeVar K (A.a ⊕ A.b) v) → ℂ) (ratPoint x u) with hF
  have hsum : Summable F := AdelicWeilDatum.summable_theta _ hrat g u A.Φ₁
  set P : Set (A.a ⊕ A.b → K) :=
    {x | A.truncated = true → ∃ j : A.b, x (Sum.inr j) ≠ 0} with hP
  have h1 : ∑' x : A.Pts, A.term g x.1 u =
      (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) * ∑' x : P, F x.1 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x ↦ A.term_eq_outer hurc g x.1 u (hcoef x)
  have h2 : ∑' x : P, F x.1 + ∑' x : ↥Pᶜ, F x.1 = A.𝒟₁.theta g u A.Φ₁ :=
    hsum.tsum_subtype_add_tsum_subtype_compl P
  have h3 : ∑' x : ↥Pᶜ, F x.1 =
      if A.truncated = true then
        (∏ᶠ v, A.𝒟b.restrictFactor A.S g v) * A.𝒟a.theta g u A.Φ₀
      else 0 := by
    by_cases ht : A.truncated = true
    · rw [ite_eq_left ht, ← (A.complEquiv ht).tsum_eq, AdelicWeilDatum.theta, ← tsum_mul_left]
      exact tsum_congr fun x ↦ A.weilRep_Φ₁_restrict (hurb ht) g x u (hext ht x)
    · rw [ite_eq_right ht]
      have hempty : IsEmpty ↥Pᶜ := ⟨fun x ↦ x.2 fun h ↦ absurd h ht⟩
      exact tsum_empty
  rw [h1, ← h2, h3]
  by_cases ht : A.truncated = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    ring
  · rw [ite_eq_right ht, ite_eq_right ht]
    ring

/-- **The pseudo-theta series in terms of its outer and inner theta series** (the identity
(6.2.1) of Yuan–Zhang with the local factors not yet multiplied out):
`A(g) = c_{V/V₁}(g) θ_{A,1}(g) - c_{V/V₁}(g) c_{V₁/V₀}(g) θ_{A,0}(g)`, `c(g) = ∏ᶠ v, c_v(g)`, for
`g` at which the coefficients at the places of `S` are given by the Weil representation on the
extensions, given the convergence of the sums over `u`. -/
theorem series_eq {s : A.a ⊕ A.b → Kˣ} (hrat : A.𝒟₁.IsRational s)
    (hurc : ∀ w, w ∉ A.S → (A.𝒟c.fin w).IsUnramified)
    (hurb : A.truncated = true → ∀ w, w ∉ A.S → (A.𝒟b.fin w).IsUnramified)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (hcoef : ∀ (u : Kˣ) (x : A.Pts), ∀ w ∈ A.S,
      A.coef w (evalFiniteGL K w g)
          ((fun i ↦ algebraMap K (LocField w) (x.1 i)), locUnit w u) =
        ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.ext w) :
          (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x.1 i)), locUnit w u))
    (hext : A.truncated = true → ∀ (u : Kˣ) (x : A.a → K), ∀ w ∈ A.S,
      ((A.𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (A.ext w) :
          (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) =
        ((A.𝒟a.fin w).simRepGL (evalFiniteGL K w g) (A.ext₀ w) :
          (A.a → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u))
    (hq₁ : Summable fun q : Kˣ ⧸ unitSquares K A.μ ↦ A.𝒟₁.theta g q.out A.Φ₁)
    (hq₀ : A.truncated = true →
      Summable fun q : Kˣ ⧸ unitSquares K A.μ ↦ A.𝒟a.theta g q.out A.Φ₀) :
    A.series g = (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) * A.outerTheta g -
      (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) *
        ((∏ᶠ v, A.𝒟b.restrictFactor A.S g v) * A.innerTheta g) := by
  have h1 : A.series g = ∑' q : Kˣ ⧸ unitSquares K A.μ,
      ((∏ᶠ v, A.𝒟c.restrictFactor A.S g v) * A.𝒟₁.theta g q.out A.Φ₁ -
        if A.truncated = true then
          (∏ᶠ v, A.𝒟c.restrictFactor A.S g v) * ((∏ᶠ v, A.𝒟b.restrictFactor A.S g v) *
            A.𝒟a.theta g q.out A.Φ₀)
        else 0) :=
    tsum_congr fun q ↦ A.tsum_term hrat hurc hurb g q.out (hcoef q.out)
      fun ht ↦ hext ht q.out
  rw [h1, outerTheta, innerTheta]
  by_cases ht : A.truncated = true
  · simp only [ht, ↓reduceIte]
    rw [Summable.tsum_sub (hq₁.mul_left _) (((hq₀ ht).mul_left _).mul_left _), tsum_mul_left,
      tsum_mul_left, tsum_mul_left]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_zero]
    rw [tsum_mul_left]

end Sum

end PseudoThetaDatum

end ERH.Colmez

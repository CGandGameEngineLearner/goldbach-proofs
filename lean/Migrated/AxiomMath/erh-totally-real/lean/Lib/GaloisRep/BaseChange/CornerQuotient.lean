import Lib.GaloisRep.BaseChange.CornerTransport

/-!
# Congruence levels that match on an idempotent corner

`New.cocyclesSplit_and_isMatchingPair_of_congruence` asks that the endomorphism `τ` of the
profinite ring `O` be tame at level `0`: some element of `O` has trace `1`. For the integral adeles
of a step `E' / E` this fails as soon as one place is wildly ramified. Here the trace is asked to be
`1` only on an idempotent `ε` that contains the support `u` of the level; the lemma is applied to
the quotients of `O` and `R` by `1 - ε` and transported back with
`New.cocyclesSplit_and_isMatchingPair_of_corner`.

## Main result

* `New.cocyclesSplit_and_isMatchingPair_of_congruence_of_corner`
-/

open Matrix Polynomial Set

namespace New

open U

/-- The involution on the quotient of a commutative ring with involution by an ideal that `star`
maps into itself. -/
@[instance_reducible]
def quotientStarRing {S : Type*} [CommRing S] [StarRing S] (I : Ideal S)
    (hI : ∀ x ∈ I, star x ∈ I) : StarRing (S ⧸ I) where
  star := Ideal.quotientMap I (starRingEnd S) fun x hx ↦ hI x hx
  star_involutive x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (star_star x)
  star_mul x y := by rw [map_mul, mul_comm]
  star_add x y := map_add _ x y

/-- The units `d` of a commutative ring with `f * d = f`. -/
def unitsFixing {S : Type*} [CommRing S] (f : S) : Subgroup Sˣ where
  carrier := {d | f * d = f}
  mul_mem' {a b} ha hb := by
    show f * (a * b : S) = f
    rw [← mul_assoc, show f * (a : S) = f from ha, show f * (b : S) = f from hb]
  one_mem' := mul_one f
  inv_mem' {a} ha := by
    show f * ((a⁻¹ : Sˣ) : S) = f
    nth_rewrite 1 [← show f * (a : S) = f from ha]
    exact Units.mul_inv_cancel_right f a

/-- A surjective ring map `π : S → S'` with `π x = 0 ↔ ε * x = 0` carries a profinite ring to a
profinite ring. -/
lemma IsProfiniteRing.of_surjective {S S' : Type*} [CommRing S] [CommRing S']
    (hS : IsProfiniteRing S) (π : S →+* S') (hπ_surj : Function.Surjective π) {ε : S}
    (hπ_ker : ∀ x : S, π x = 0 ↔ ε * x = 0) : IsProfiniteRing S' := by
  intro x'
  choose x hx using fun N ↦ hπ_surj (x' N)
  obtain ⟨L, hL, -⟩ := hS x
  -- A limit `L'` of `x'`, lifted to `L₁`, makes `ε * L₁` a limit of `ε * x`.
  have h_lim (L₁ : S)
      (h : ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, (Nat.cast M : S') ∣ x' N - π L₁) :
      ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, (Nat.cast M : S) ∣ ε * x N - ε * L₁ := by
    intro M hM
    refine (h M hM).mono fun N hN ↦ ?_
    obtain ⟨y', hy'⟩ := hN
    obtain ⟨y, rfl⟩ := hπ_surj y'
    have h_zero : π (x N - L₁ - M * y) = 0 := by
      rw [map_sub, map_sub, map_mul, map_natCast, hx, hy', sub_self]
    exact ⟨ε * y, by linear_combination (hπ_ker _).mp h_zero⟩
  refine ⟨π L, fun M hM ↦ (hL M hM).mono fun N hN ↦ ?_, fun L' hL' ↦ ?_⟩
  · simpa [hx] using map_dvd π hN
  · obtain ⟨L₁, rfl⟩ := hπ_surj L'
    have h_eq : ε * L₁ = ε * L :=
      (hS fun N ↦ ε * x N).unique (h_lim L₁ hL')
        (h_lim L fun M hM ↦ (hL M hM).mono fun N hN ↦ by simpa [hx] using map_dvd π hN)
    exact eq_of_sub_eq_zero <| by
      rw [← map_sub, hπ_ker]
      linear_combination h_eq

/-- Let `O` be integrally closed in `R` and `ε` an idempotent of `O`. If `πO : O → O'` and
`πR : R → R'` are surjective ring maps with kernels the annihilators of `ε`, compatible with the
algebra structures, then `O'` is integrally closed in `R'`. -/
lemma isIntegrallyClosedIn_of_surjective_of_idempotent {O R O' R' : Type*} [CommRing O]
    [CommRing R] [Algebra O R] [CommRing O'] [CommRing R'] [Algebra O' R']
    (h_closed : IsIntegrallyClosedIn O R) (πO : O →+* O') (πR : R →+* R')
    (hπR_surj : Function.Surjective πR) {ε : O} (hε : ε * ε = ε)
    (hπO_ker : ∀ x : O, πO x = 0 ↔ ε * x = 0)
    (hπR_ker : ∀ y : R, πR y = 0 ↔ algebraMap O R ε * y = 0)
    (hπ_alg : ∀ x : O, algebraMap O' R' (πO x) = πR (algebraMap O R x))
    (hπO_surj : Function.Surjective πO) : IsIntegrallyClosedIn O' R' := by
  set ι : O →+* R := algebraMap O R
  have h_comp : (algebraMap O' R').comp πO = πR.comp ι := RingHom.ext hπ_alg
  have hπε : πR (ι ε) = 1 := eq_of_sub_eq_zero <| by
    rw [← map_one πR, ← map_sub, hπR_ker, mul_sub, ← map_mul, hε, mul_one, sub_self]
  refine isIntegrallyClosedIn_iff.mpr ⟨fun a' b' hab ↦ ?_, fun {x'} hx' ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hπO_surj a'
    obtain ⟨b, rfl⟩ := hπO_surj b'
    refine eq_of_sub_eq_zero ?_
    rw [← map_sub, hπO_ker]
    apply h_closed.algebraMap_injective
    have h_zero : πR (ι (a - b)) = 0 := by rw [← hπ_alg, map_sub, map_sub, hab, sub_self]
    rw [map_mul, map_zero]
    exact (hπR_ker _).mp h_zero
  · obtain ⟨x, rfl⟩ := hπR_surj x'
    obtain ⟨Q', hQ'_monic, hQ'_root⟩ := hx'
    obtain ⟨Q, rfl, -, hQ_monic⟩ :=
      lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective hπO_surj Q') hQ'_monic
    -- `ε` kills the value of `Q` at `x`, so `ε * x` is a root of the monic `scaleRoots Q ε`.
    have h_kill : ι ε * Q.eval₂ ι x = 0 := by
      rw [← hπR_ker, hom_eval₂, ← h_comp, ← eval₂_map]
      exact hQ'_root
    have h_int : IsIntegral O (ι ε * x) := by
      rcases Nat.eq_zero_or_pos Q.natDegree with h_deg | h_deg
      · have h_zero : ι ε = 0 := by
          simpa [hQ_monic.natDegree_eq_zero.mp h_deg] using h_kill
        rw [h_zero, zero_mul]
        exact isIntegral_zero
      · refine ⟨scaleRoots Q ε, (monic_scaleRoots_iff ε).mpr hQ_monic, ?_⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h_deg.ne'
        have h_idem : IsIdempotentElem (ι ε) := by
          rw [IsIdempotentElem, ← map_mul, hε]
        rw [scaleRoots_eval₂_mul, hk, h_idem.pow_succ_eq, h_kill]
    obtain ⟨b, hb⟩ := (isIntegrallyClosedIn_iff.mp h_closed).2 h_int
    exact ⟨πO b, by rw [hπ_alg, hb, map_mul, hπε, one_mul]⟩

/-- In the setting of `New.cocyclesSplit_and_isMatchingPair_of_congruence`, every `σ`-fixed
characteristic polynomial of an element of `L` has a root `z` (`New.IsNormRoot`) with
`γ ∈ L → a ∈ L` for unitary `γ` with that characteristic polynomial and
`a * (u • z)(γ)ᴴ = (u • z)(γ)`. -/
lemma exists_isNormRoot_and_mem_of_congruence {O R n : Type} [CommRing O] [CommRing R]
    [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (u : O) (hO : IsProfiniteRing O)
    (hτ_tame : IsTameAtLevel τ p 0) (hc : τ c = c) (h_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm_tame : IsTameAtLevel τ p m) (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} {v : R} {M : O}
    {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} (hm_eq : u * M = m)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D)
    {g : U (1 : Matrix n n R)} (hg : g ∈ L)
    (hP : g.val.val.charpoly.map σ = g.val.val.charpoly) :
    ∃ z : Polynomial R, IsNormRoot n σ p (algebraMap O R u) D g.val.val.charpoly z ∧
      ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = g.val.val.charpoly →
        IsRootQuotient γ (algebraMap O R u • z) a.val → γ ∈ L → a ∈ L := by
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  have h_inj : (⇑ι).Injective := h_closed.algebraMap_injective
  -- As in `New.cocyclesSplit_and_isMatchingPair_of_congruence`: `ι u` is an idempotent with
  -- `ι u * ι m = ι m`, and `star` and `σ`, which fix `ι m`, fix `ι u` and `v`.
  have hu : ι u * ι u = ι u := by linear_combination (1 - ι u) * hmv + ι m * huv
  have hum : ι u * ι m = ι m := by rw [← hm_eq, map_mul, ← mul_assoc, hu]
  have h_unique {a b : R} (hmb : ι m * b = a) (hab : a * b = b) (ham : a * ι m = ι m) :
      a = ι u ∧ b = v := by
    have ha : a = ι u := by linear_combination (ι u - 1) * hmb - b * hum + (1 - a) * hmv + v * ham
    exact ⟨ha, by linear_combination (b + v) * ha - hab - b * hmv + v * hmb + huv⟩
  have h_fixed (φ : R →+* R) (hφ : φ (ι m) = ι m) : φ (ι u) = ι u ∧ φ v = v := by
    apply h_unique
    · rw [← hmv, map_mul φ, hφ]
    · rw [← map_mul φ, huv]
    · rw [← hφ, ← map_mul φ, hum]
  obtain ⟨hu_star, hv_star⟩ : star (ι u) = ι u ∧ star v = v :=
    h_fixed (starRingEnd R) (by rw [starRingEnd_apply, ← hι, hm_star])
  obtain ⟨-, hσv⟩ := h_fixed σ (by rw [← hιτ, hm_tame.1])
  choose Y hY using fun s ↦ (hL s).mp
  -- `1 + m • Y g` is the matrix of a unitary matrix over `O`, so a unit.
  obtain ⟨S, hS, -⟩ : ∃ S : U (1 : Matrix n n O), S.val.val = 1 + m • Y g hg ∧
      map ι hι (one_map_ringHom ι) S = cutAt hu hu_star g := by
    refine mem_range_map hι h_inj isUnit_one _ ?_
    simp [hY, hmv, Matrix.map_add, map_smul', smul_smul, cutAt, cutGL]
    module
  exact exists_isNormRoot_and_mem_of_mem u hO hτ_tame hc h_unit hm_star hm_tame hτ h_closed hm_eq
    hιτ hmv huv hL hD hu_star hv_star hum hσv Y hY hg ⟨S.val, hS⟩ hP

/-- For a ring map `π` with `π x = 0 ↔ e * x = 0`, two matrices have the same image under `π` if
and only if they agree after multiplication by `e`. -/
lemma map_eq_map_iff_smul_eq {R R' k l : Type*} [CommRing R] [CommRing R'] (π : R →+* R') {e : R}
    (hπ_ker : ∀ x : R, π x = 0 ↔ e * x = 0) (A B : Matrix k l R) :
    A.map π = B.map π ↔ e • A = e • B := by
  have h_entry (i : k) (j : l) : π (A i j) = π (B i j) ↔ e * A i j = e * B i j := by
    rw [← sub_eq_zero, ← map_sub, hπ_ker, mul_sub, sub_eq_zero]
  constructor
  · intro h
    ext i j
    exact (h_entry i j).mp (congrFun (congrFun h i) j)
  · intro h
    ext i j
    exact (h_entry i j).mpr (congrFun (congrFun h i) j)

/-- Let `e` be a `star`-fixed idempotent of `R` and `π : R → R'` a surjective ring map commuting
with the involutions with `π x = 0 ↔ e * x = 0`. Then every unitary matrix over `R'` is the image
of a unitary matrix over `R`. -/
lemma U.exists_map_eq_of_idempotent {R R' n : Type*} [CommRing R] [CommRing R'] [StarRing R]
    [StarRing R'] [Fintype n] [DecidableEq n] (π : R →+* R') (hπ_surj : Function.Surjective π)
    (hπ_star : ∀ x : R, π (star x) = star (π x)) {e : R} (he : e * e = e) (he_star : star e = e)
    (hπ_ker : ∀ x : R, π x = 0 ↔ e * x = 0) (g' : U (1 : Matrix n n R')) :
    ∃ g : U (1 : Matrix n n R), U.map π hπ_star (one_map_ringHom π) g = g' := by
  have hπe : π e = 1 := eq_of_sub_eq_zero <| by
    rw [← map_one π, ← map_sub, hπ_ker, mul_sub, he, mul_one, sub_self]
  choose G₀ hG₀ using fun i j ↦ hπ_surj (g'.val.val i j)
  let G : Matrix n n R := Matrix.of G₀
  have hG : G.map π = g'.val.val := by
    ext i j
    exact hG₀ i j
  have hGG : e • (Gᴴ * G) = e • (1 : Matrix n n R) := by
    refine (map_eq_map_iff_smul_eq π hπ_ker _ _).mp ?_
    have h_map := map_conjTranspose_mul_mul π hπ_star G 1
    rw [Matrix.mul_one, hG, one_map_ringHom, mem_U.mp g'.prop] at h_map
    rw [h_map, one_map_ringHom]
  have h1 : e * (1 - e) = 0 := by linear_combination -he
  have h2 : (1 - e) * e = 0 := by linear_combination -he
  have h3 : (1 - e) * (1 - e) = 1 - e := by linear_combination he
  have hX : (e • G + (1 - e) • (1 : Matrix n n R))ᴴ * 1 * (e • G + (1 - e) • 1) = 1 := by
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, star_sub, star_one,
      he_star, Matrix.mul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
      smul_smul, smul_add, he, h1, h2, h3, zero_smul, add_zero, zero_add]
    rw [hGG, ← add_smul, add_sub_cancel, one_smul]
  refine ⟨U.of isUnit_one _ hX, Subtype.ext (Units.ext ?_)⟩
  show (e • G + (1 - e) • (1 : Matrix n n R)).map π = g'.val.val
  rw [← hG]
  ext i j
  simp [hπe]

/-- `New.cocyclesSplit_and_isMatchingPair_of_congruence_of_corner` with the quotients of `O` and `R`
by `1 - ε` replaced by any rings `O'` and `R'` that receive surjective ring maps `πO` and `πR` from
`O` and `R` with kernels the annihilators of `ε`, compatible with the involutions, the algebra
structures and endomorphisms `τ'` and `σ'`. -/
lemma cocyclesSplit_and_isMatchingPair_of_congruence_of_surjective {O R O' R' n : Type}
    [CommRing O] [CommRing R] [Algebra O R] [StarRing O] [CommRing O'] [CommRing R']
    [Algebra O' R'] [StarRing O'] [StarRing R'] {τ : O →+* O} {p : ℕ} {m c : O} (ε u : O)
    (hO : IsProfiniteRing O) (hε : ε * ε = ε) (hε_star : star ε = ε) (hτε : τ ε = ε)
    (hεu : ε * u = u) (hτ_pow : τ ^ p = 1) (hp : 0 < p)
    (h_trace : ∃ e : O, ε * ∑ i ∈ Finset.range p, (τ ^ i) e = ε)
    (hc : τ c = c) (h_unit : IsUnit (c - star c)) (hm_star : star m = m) (hτm : τ m = m)
    (hm_inertia : ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal O) [P.IsPrime],
      (∀ x : O, (τ ^ i) x - x ∈ P) → m ∈ P)
    (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] [StarModule O R]
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} (hσ : ∀ (x : R), σ (star x) = star (σ x))
    {v : R} {M : O} {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} {A : Type*}
    {j : A → U (1 : Matrix n n R)} (hm_eq : u * M = m)
    (hL_tw : ∀ k ∈ L, mapEnd (n := n) (σ := σ) hσ k ∈ L)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D)
    (πO : O →+* O') (πR : R →+* R') (hπO_surj : Function.Surjective πO)
    (hπR_surj : Function.Surjective πR) (hπO_star : ∀ x : O, πO (star x) = star (πO x))
    (hπR_star : ∀ x : R, πR (star x) = star (πR x)) (hπO_ker : ∀ x : O, πO x = 0 ↔ ε * x = 0)
    (hπR_ker : ∀ y : R, πR y = 0 ↔ algebraMap O R ε * y = 0)
    (hπ_alg : ∀ x : O, algebraMap O' R' (πO x) = πR (algebraMap O R x))
    {τ' : O' →+* O'} {σ' : R' →+* R'} (hπτ : ∀ x : O, πO (τ x) = τ' (πO x))
    (hπσ : ∀ x : R, πR (σ x) = σ' (πR x)) :
    CocyclesSplit p (algebraMap O R u) L (mapEnd hσ) ∧
    IsMatchingPair (A := A) hσ p (algebraMap O R u) D j L (indicator L 1 ∘ j) (indicator L 1) := by
  classical
  set ι : O →+* R := algebraMap O R
  have hι : ∀ x : O, ι (star x) = star (ι x) := algebraMap_star_comm
  -- `ι ε` is an idempotent of `R` fixed by `star` and `σ`, and `u` and `v` are supported on it.
  have he : ι ε * ι ε = ι ε := by rw [← map_mul, hε]
  have he_star : star (ι ε) = ι ε := by rw [← hι, hε_star]
  have hσe : σ (ι ε) = ι ε := by rw [← hιτ, hτε]
  have heu : ι ε * ι u = ι u := by rw [← map_mul, hεu]
  have hev : ι ε * v = v := by rw [← huv, ← mul_assoc, heu]
  have hπε : πO ε = 1 := eq_of_sub_eq_zero <| by
    rw [← map_one πO, ← map_sub, hπO_ker, mul_sub, hε, mul_one, sub_self]
  -- The structures on `O'` and `R'` are compatible, as those on `O` and `R` are.
  have : StarModule O' R' := ⟨fun a' x' ↦ by
    obtain ⟨a, rfl⟩ := hπO_surj a'
    obtain ⟨x, rfl⟩ := hπR_surj x'
    rw [Algebra.smul_def, Algebra.smul_def, ← hπO_star, hπ_alg, hπ_alg, ← hπR_star x, ← map_mul,
      ← map_mul, ← hπR_star, star_mul', hι]⟩
  have hτ' : ∀ x : O', τ' (star x) = star (τ' x) := fun x' ↦ by
    obtain ⟨x, rfl⟩ := hπO_surj x'
    rw [← hπO_star, ← hπτ, hτ, hπO_star, hπτ]
  have hσ' : ∀ x : R', σ' (star x) = star (σ' x) := fun x' ↦ by
    obtain ⟨x, rfl⟩ := hπR_surj x'
    rw [← hπR_star, ← hπσ, hσ, hπR_star, hπσ]
  have hτ'_pow (i : ℕ) (x : O) : (τ' ^ i) (πO x) = πO ((τ ^ i) x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_apply,
        RingHom.comp_apply, ← hπτ, ih]
  have hτ'_one : τ' ^ p = 1 := RingHom.ext fun x' ↦ by
    obtain ⟨x, rfl⟩ := hπO_surj x'
    rw [hτ'_pow, hτ_pow]
    rfl
  -- `τ'` is tame at the levels `0` and `πO m`: the trace of `πO e` is `1`.
  obtain ⟨e, he_trace⟩ := h_trace
  have h_trace' : ∑ i ∈ Finset.range p, (τ' ^ i) (πO e) - 1 = 0 := by
    simp only [hτ'_pow]
    rw [← map_sum, ← map_one πO, ← map_sub, hπO_ker, mul_sub, he_trace, mul_one, sub_self]
  have hO' : IsProfiniteRing O' := hO.of_surjective πO hπO_surj hπO_ker
  have h_tame0 : IsTameAtLevel τ' p 0 :=
    ⟨map_zero τ', ⟨πO e, by rw [h_trace']⟩, hτ'_one, hp, fun _ _ P _ _ ↦ P.zero_mem⟩
  have h_tame_m : IsTameAtLevel τ' p (πO m) := by
    refine ⟨by rw [← hπτ, hτm], ⟨πO e, by rw [h_trace']; exact dvd_zero _⟩, hτ'_one, hp,
      fun i hi P' _ hP' ↦ ?_⟩
    exact Ideal.mem_comap.mp <| hm_inertia i hi (P'.comap πO) fun x ↦ by
      rw [Ideal.mem_comap, map_sub, ← hτ'_pow]
      exact hP' (πO x)
  have hc' : τ' (πO c) = πO c := by rw [← hπτ, hc]
  have h_unit' : IsUnit (πO c - star (πO c)) := by
    rw [← hπO_star, ← map_sub]
    exact h_unit.map πO
  have hm_star' : star (πO m) = πO m := by rw [← hπO_star, hm_star]
  have h_closed' : IsIntegrallyClosedIn O' R' :=
    isIntegrallyClosedIn_of_surjective_of_idempotent h_closed πO πR hπR_surj hε hπO_ker hπR_ker
      hπ_alg hπO_surj
  have hm_eq' : πO u * πO M = πO m := by rw [← map_mul, hm_eq]
  have hιτ' : ∀ x' : O', algebraMap O' R' (τ' x') = σ' (algebraMap O' R' x') := fun x' ↦ by
    obtain ⟨x, rfl⟩ := hπO_surj x'
    rw [← hπτ, hπ_alg, hπ_alg, hιτ, hπσ]
  have hmv' : algebraMap O' R' (πO m) * πR v = algebraMap O' R' (πO u) := by
    rw [hπ_alg, hπ_alg, ← map_mul, hmv]
  have huv' : algebraMap O' R' (πO u) * πR v = πR v := by rw [hπ_alg, ← map_mul, huv]
  -- `L'` is the image of `L`, and `L` is its preimage.
  let φ : U (1 : Matrix n n R) →* U (1 : Matrix n n R') := U.map πR hπR_star (one_map_ringHom πR)
  have hφ_val (g : U (1 : Matrix n n R)) : (φ g).val.val = g.val.val.map πR := rfl
  have h_ker_mat (B C : Matrix n n R) : B.map πR = C.map πR ↔ ι ε • B = ι ε • C :=
    map_eq_map_iff_smul_eq πR hπR_ker B C
  have h_smul_sub (B : Matrix n n R) : v • (B - 1) = v • (ι ε • B) - v • 1 := by
    rw [smul_smul, mul_comm v, hev, smul_sub]
  have h_sat : ∀ g : U (1 : Matrix n n R), g ∈ L ↔ φ g ∈ L.map φ := by
    refine fun g ↦ ⟨Subgroup.mem_map_of_mem φ, fun hg ↦ ?_⟩
    obtain ⟨h, hh, hhg⟩ := Subgroup.mem_map.mp hg
    have h_eq : ι ε • h.val.val = ι ε • g.val.val :=
      (h_ker_mat _ _).mp (by rw [← hφ_val, ← hφ_val, hhg])
    obtain ⟨Y, hY⟩ := (hL h).mp hh
    exact (hL g).mpr ⟨Y, by rw [hY, h_smul_sub, h_smul_sub, h_eq]⟩
  have h_map (Y : Matrix n n O) : (Y.map πO).map (algebraMap O' R') = (Y.map ι).map πR := by
    ext i j
    exact hπ_alg _
  have h_map_smul (B : Matrix n n R) : (v • (B - 1)).map πR = πR v • (B.map πR - 1) := by
    simp [Matrix.map_sub, map_smul']
  have hL' : ∀ g' : U (1 : Matrix n n R'), g' ∈ L.map φ ↔
      ∃ Y' : Matrix n n O', Y'.map (algebraMap O' R') = πR v • (g'.val.val - 1) := by
    refine fun g' ↦ ⟨fun hg' ↦ ?_, ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg'
      obtain ⟨Y, hY⟩ := (hL h).mp hh
      exact ⟨Y.map πO, by rw [h_map, hY, h_map_smul, hφ_val]⟩
    · rintro ⟨Y', hY'⟩
      obtain ⟨g, rfl⟩ := exists_map_eq_of_idempotent πR hπR_surj hπR_star he he_star hπR_ker g'
      refine Subgroup.mem_map_of_mem φ ((hL g).mpr ?_)
      choose Y₀ hY₀ using fun i j ↦ hπO_surj (Y' i j)
      have hY₀_map : (Matrix.of Y₀).map πO = Y' := by
        ext i j
        exact hY₀ i j
      have h_eq : ι ε • (Matrix.of Y₀).map ι = ι ε • (v • (g.val.val - 1)) :=
        (h_ker_mat _ _).mp (by rw [← h_map, hY₀_map, hY', h_map_smul, ← hφ_val])
      refine ⟨ε • Matrix.of Y₀, ?_⟩
      have h_scale : (ε • Matrix.of Y₀).map ι = ι ε • (Matrix.of Y₀).map ι := by
        ext i j
        exact map_mul ι _ _
      rw [h_scale, h_eq, smul_smul, hev]
  have hL_tw' : ∀ k ∈ L.map φ, mapEnd (n := n) (σ := σ') hσ' k ∈ L.map φ := by
    intro k hk
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hk
    have h_comm : mapEnd hσ' (φ h) = φ (mapEnd hσ h) :=
      Subtype.ext (Units.ext (by
        ext i j
        exact (hπσ _).symm))
    rw [h_comm]
    exact Subgroup.mem_map_of_mem φ (hL_tw h hh)
  -- `D'` is the image of the elements of `D` that are `1` off `ι ε`.
  let D' : Subgroup R'ˣ := (D ⊓ unitsFixing (1 - ι ε)).map (Units.map (πR : R →* R'))
  have hD_lift : ∀ d' ∈ D', ∃ d ∈ D, πR (d : R) = (d' : R') ∧ (1 - ι ε) * (d : R) = 1 - ι ε := by
    intro d' hd'
    obtain ⟨d, ⟨hdD, hd_fix⟩, rfl⟩ := Subgroup.mem_map.mp hd'
    exact ⟨d, hdD, rfl, hd_fix⟩
  have hD' : ∀ (y' z' : O') (h_inv : (1 + algebraMap O' R' (πO M * y')) *
      (1 + algebraMap O' R' (πO M * z')) = 1), Units.mkOfMulEqOne _ _ h_inv ∈ D' := by
    intro y' z'
    obtain ⟨y, rfl⟩ := hπO_surj y'
    obtain ⟨z, rfl⟩ := hπO_surj z'
    intro h_inv
    have h_zero : ι ε * ((1 + ι (M * y)) * (1 + ι (M * z)) - 1) = 0 := by
      rw [← hπR_ker, map_sub, map_mul πR, map_add, map_add, map_one, ← hπ_alg, ← hπ_alg,
        map_mul πO, map_mul πO, h_inv, sub_self]
    have h_one : (1 + ι (M * (ε * y))) * (1 + ι (M * (ε * z))) = 1 := by
      simp only [map_mul] at h_zero ⊢
      linear_combination h_zero + (ι M * ι M * ι y * ι z) * he
    refine Subgroup.mem_map.mpr
      ⟨Units.mkOfMulEqOne _ _ h_one, ⟨hD _ _ h_one, ?_⟩, Units.ext ?_⟩
    · show (1 - ι ε) * (1 + ι (M * (ε * y))) = 1 - ι ε
      rw [map_mul, map_mul]
      linear_combination (-(ι M * ι y)) * he
    · show πR (1 + ι (M * (ε * y))) = 1 + algebraMap O' R' (πO M * πO y)
      rw [map_add, map_one, ← hπ_alg, map_mul πO, map_mul πO, hπε, one_mul]
  -- The lemma for `O'` and `R'`, transported to `R`.
  have h_split := (cocyclesSplit_and_isMatchingPair_of_congruence (A := A)
    (j := fun a ↦ φ (j a)) (πO u) hO' h_tame0 hc' h_unit' hm_star' h_tame_m hτ' inferInstance
    h_closed' hσ' hm_eq' hL_tw' hιτ' hmv' huv' hL' hD').1
  rw [hπ_alg] at h_split
  refine cocyclesSplit_and_isMatchingPair_of_corner πR hπR_surj hπR_star he he_star hπR_ker heu hσ
    hσ' hπσ hσe h_sat hL_tw hD_lift j h_split fun g' hg' hP ↦ ?_
  have h_root := exists_isNormRoot_and_mem_of_congruence (πO u) hO' h_tame0 hc' h_unit' hm_star'
    h_tame_m hτ' h_closed' hm_eq' hιτ' hmv' huv' hL' hD' hg' hP
  rwa [hπ_alg] at h_root

/-- The statement of `New.cocyclesSplit_and_isMatchingPair_of_congruence`, with tameness of `τ` at
level `0` replaced by: `ε` is an idempotent of `O` fixed by `star` and `τ` with `ε * u = u`, and
some `e` has `ε * ∑ i < p, (τ ^ i) e = ε`. Tameness at level `m` is asked without its trace clause,
which follows. -/
lemma cocyclesSplit_and_isMatchingPair_of_congruence_of_corner {O R n : Type} [CommRing O]
    [CommRing R] [Algebra O R] [StarRing O] {τ : O →+* O} {p : ℕ} {m c : O} (ε u : O)
    (hO : IsProfiniteRing O) (hε : ε * ε = ε) (hε_star : star ε = ε) (hτε : τ ε = ε)
    (hεu : ε * u = u) (hτ_pow : τ ^ p = 1) (hp : 0 < p)
    (h_trace : ∃ e : O, ε * ∑ i ∈ Finset.range p, (τ ^ i) e = ε)
    (hc : τ c = c) (h_unit : IsUnit (c - star c)) (hm_star : star m = m) (hτm : τ m = m)
    (hm_inertia : ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal O) [P.IsPrime],
      (∀ x : O, (τ ^ i) x - x ∈ P) → m ∈ P)
    (hτ : ∀ x : O, τ (star x) = star (τ x))
    [Fintype n] [DecidableEq n] [StarRing R] (h_starModule : StarModule O R)
    (h_closed : IsIntegrallyClosedIn O R) {σ : R →+* R} (hσ : ∀ (x : R), σ (star x) = star (σ x))
    {v : R} {M : O} {L : Subgroup (U (1 : Matrix n n R))} {D : Subgroup Rˣ} {A : Type*}
    {j : A → U (1 : Matrix n n R)} (hm_eq : u * M = m)
    (hL_tw : ∀ k ∈ L, mapEnd (n := n) (σ := σ) hσ k ∈ L)
    (hιτ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x))
    (hmv : algebraMap O R m * v = algebraMap O R u) (huv : algebraMap O R u * v = v)
    (hL : ∀ g : U (1 : Matrix n n R),
      g ∈ L ↔ ∃ Y : Matrix n n O, Matrix.map Y (algebraMap O R) = v • (g.val.val - 1))
    (hD : ∀ (y z : O) (h_inv : (1 + algebraMap O R (M * y)) * (1 + algebraMap O R (M * z)) = 1),
      Units.mkOfMulEqOne (1 + algebraMap O R (M * y)) (1 + algebraMap O R (M * z)) h_inv ∈ D) :
    CocyclesSplit p (algebraMap O R u) L (mapEnd hσ) ∧
    IsMatchingPair (A := A) hσ p (algebraMap O R u) D j L (indicator L 1 ∘ j) (indicator L 1) := by
  set ι : O →+* R := algebraMap O R
  -- The quotients of `O` and `R` by `1 - ε`; their kernels are the annihilators of `ε`.
  have h_ker {S : Type} [CommRing S] {e : S} (he : e * e = e) (x : S) :
      Ideal.Quotient.mk (Ideal.span {1 - e}) x = 0 ↔ e * x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    exact ⟨fun ⟨a, ha⟩ ↦ by linear_combination (-a) * he - e * ha,
      fun h ↦ ⟨x, by linear_combination -h⟩⟩
  have h_span {S : Type} [CommRing S] {e : S} (φ : S →+* S) (hφ : φ e = e) :
      Ideal.span {1 - e} ≤ (Ideal.span {1 - e}).comap φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show φ (1 - e) ∈ Ideal.span {1 - e}
    rw [map_sub, map_one, hφ]
    exact Ideal.mem_span_singleton_self _
  have he : ι ε * ι ε = ι ε := by rw [← map_mul, hε]
  have he_star : star (ι ε) = ι ε := by rw [← algebraMap_star_comm, hε_star]
  have hσe : σ (ι ε) = ι ε := by rw [← hιτ, hτε]
  have h_le : Ideal.span {1 - ε} ≤ (Ideal.span {1 - ι ε}).comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show ι (1 - ε) ∈ Ideal.span {1 - ι ε}
    rw [map_sub, map_one]
    exact Ideal.mem_span_singleton_self _
  let _ : StarRing (O ⧸ Ideal.span {1 - ε}) :=
    quotientStarRing _ (h_span (starRingEnd O) hε_star)
  let _ : StarRing (R ⧸ Ideal.span {1 - ι ε}) :=
    quotientStarRing _ (h_span (starRingEnd R) he_star)
  let _ : Algebra (O ⧸ Ideal.span {1 - ε}) (R ⧸ Ideal.span {1 - ι ε}) :=
    (Ideal.quotientMap _ ι h_le).toAlgebra
  exact cocyclesSplit_and_isMatchingPair_of_congruence_of_surjective ε u hO hε hε_star hτε hεu
    hτ_pow hp h_trace hc h_unit hm_star hτm hm_inertia hτ h_closed hσ hm_eq hL_tw hιτ hmv huv hL hD
    (Ideal.Quotient.mk _) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    Ideal.Quotient.mk_surjective (fun _ ↦ rfl) (fun _ ↦ rfl) (h_ker hε) (h_ker he) (fun _ ↦ rfl)
    (τ' := Ideal.quotientMap _ τ (h_span τ hτε)) (σ' := Ideal.quotientMap _ σ (h_span σ hσe))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end New

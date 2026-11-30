import Lib.GaloisRep.BaseChange.CongruenceLevelMatching

/-!
# Split cocycles and matching pairs transported from an idempotent corner

Let `ε` be an idempotent of a commutative ring `R` with involution and `π : R → R'` a surjective
ring map with kernel `{x | ε * x = 0}`, so that `R'` is the factor of `R` cut out by `ε`. For a
subgroup `L` of the unitary group over `R` that is determined by its image in the unitary group
over `R'`, and for `u` supported on `ε` (`ε * u = u`), the two conclusions of
`New.cocyclesSplit_and_isMatchingPair_of_congruence` over `R` follow from the corresponding
statements over `R'`.

## Main result

* `New.cocyclesSplit_and_isMatchingPair_of_corner`
-/

open Matrix Polynomial Set

namespace New

open U

section CornerAux

variable {R R' : Type*} [CommRing R] [CommRing R'] (π : R →+* R') {ε : R}

/-- Two-part test: if `π` kills exactly the `x` with `ε * x = 0`, then two elements with the same
image under `π` and the same `(1 - ε)`-part are equal. -/
lemma eq_of_map_eq_of_corner_mul_eq (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0) {x y : R}
    (h_map : π x = π y) (h_off : (1 - ε) * x = (1 - ε) * y) : x = y := by
  have h_on : ε * (x - y) = 0 := (hπ_ker _).mp (by simp [h_map])
  linear_combination h_on + h_off

/-- The two-part test `New.eq_of_map_eq_of_corner_mul_eq` for matrices, entry by entry. -/
lemma matrix_eq_of_map_eq_of_corner_smul_eq (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0)
    {m : Type*} {X Y : Matrix m m R} (h_map : X.map π = Y.map π)
    (h_off : (1 - ε) • X = (1 - ε) • Y) : X = Y := by
  ext i j
  exact eq_of_map_eq_of_corner_mul_eq π hπ_ker (congrFun (congrFun h_map i) j)
    (congrFun (congrFun h_off i) j)

/-- The two-part test `New.eq_of_map_eq_of_corner_mul_eq` for polynomials, coefficient by
coefficient. -/
lemma polynomial_eq_of_map_eq_of_corner_mul_eq (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0)
    {P Q : R[X]} (h_map : P.map π = Q.map π) (h_off : C (1 - ε) * P = C (1 - ε) * Q) : P = Q := by
  ext k
  refine eq_of_map_eq_of_corner_mul_eq π hπ_ker ?_ ?_
  · simpa using congrArg (fun T ↦ T.coeff k) h_map
  · simpa only [coeff_C_mul] using congrArg (fun T ↦ T.coeff k) h_off

/-- If `ε` is idempotent and `π` kills exactly the `x` with `ε * x = 0`, then `π ε = 1`. -/
lemma map_eq_one_of_corner (hε : ε * ε = ε) (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0) : π ε = 1 := by
  have h_off : π (1 - ε) = 0 := (hπ_ker _).mpr (by linear_combination -hε)
  rw [map_sub, map_one] at h_off
  linear_combination -h_off

/-- Applying a ring map to the entries commutes with scalar multiplication of matrices. -/
lemma map_smul_matrix {m : Type*} (c : R) (X : Matrix m m R) :
    (c • X).map π = π c • X.map π := by
  ext i j
  simp

/-- Every polynomial over `R'` is the image under the surjection `π` of a polynomial over `R`
whose `(1 - ε)`-part is that of `1`. -/
lemma exists_polynomial_lift_of_corner (hπ_surj : Function.Surjective π) (hε : ε * ε = ε)
    (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0) (z' : R'[X]) :
    ∃ z : R[X], z.map π = z' ∧ C (1 - ε) * z = C (1 - ε) := by
  obtain ⟨Z, rfl⟩ := Polynomial.map_surjective π hπ_surj z'
  have hπε : π ε = 1 := map_eq_one_of_corner π hε hπ_ker
  refine ⟨C ε * Z + C (1 - ε), by simp [hπε], ?_⟩
  have h_zero : C (1 - ε) * C ε = (0 : R[X]) := by
    rw [← C_mul, show (1 - ε) * ε = 0 by linear_combination -hε, C_0]
  have h_idem : C (1 - ε) * C (1 - ε) = (C (1 - ε) : R[X]) := by
    rw [← C_mul, show (1 - ε) * (1 - ε) = 1 - ε by linear_combination hε]
  rw [mul_add, ← mul_assoc, h_zero, zero_mul, zero_add, h_idem]

/-- For an idempotent `f` and a square matrix `X` whose `f`-part is that of `1`, the `f`-part of
`det X` is that of `1`. -/
lemma mul_det_eq_of_smul_eq_smul_one {f : R} (hf : f * f = f) {m : ℕ}
    {X : Matrix (Fin m) (Fin m) R} (hX : f • X = f • 1) : f * X.det = f := by
  cases m with
  | zero => simp
  | succ k =>
    have h_det := congrArg Matrix.det hX
    have h_pow : f ^ (k + 1) = f := IsIdempotentElem.pow_succ_eq k hf
    simpa [Matrix.det_smul, h_pow] using h_det

/-- If `C f * z = C f`, then the `f`-part of the value of `z` at a square matrix is that of `1`. -/
lemma smul_aeval_eq_smul_one_of_C_mul_eq {f : R} {z : R[X]} (hz : C f * z = C f)
    {m : Type*} [Fintype m] [DecidableEq m] (Y : Matrix m m R) :
    f • aeval Y z = f • (1 : Matrix m m R) := by
  have h_eval := congrArg (aeval Y) hz
  rwa [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h_eval

/-- If `C f * z = C f` for an `f` fixed by `σ`, then the product `N` of the first `p`
conjugates of `z` under `σ` also has `C f * N = C f`. -/
lemma C_mul_twistedNorm_map_eq {f : R} {σ : R →+* R} (hσf : σ f = f)
    {z : R[X]} (hz : C f * z = C f) (p : ℕ) :
    C f * twistedNorm (Polynomial.map σ) p z = C f := by
  have h_iterate (i : ℕ) : C f * (Polynomial.map σ)^[i] z = C f := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      have h_map := congrArg (Polynomial.map σ) ih
      rw [Function.iterate_succ_apply']
      rwa [Polynomial.map_mul, Polynomial.map_C, hσf] at h_map
  induction p with
  | zero => simp [twistedNorm]
  | succ p ih => rw [twistedNorm_succ, ← mul_assoc, ih, h_iterate]

variable [StarRing R] [StarRing R'] {n : Type*} [Fintype n] [DecidableEq n]

/-- Every unitary matrix over `R'` is the image under the surjection `π` of a unitary matrix over
`R` whose `(1 - ε)`-part is that of `1`. -/
lemma exists_unitary_lift_of_corner (hπ_surj : Function.Surjective π)
    (hπ_star : ∀ x : R, π (star x) = star (π x)) (hε : ε * ε = ε) (hε_star : star ε = ε)
    (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0) (g' : U (1 : Matrix n n R')) :
    ∃ g : U (1 : Matrix n n R), U.map π hπ_star (one_map_ringHom π) g = g' ∧
      (1 - ε) • g.val.val = (1 - ε) • 1 := by
  have hπε : π ε = 1 := map_eq_one_of_corner π hε hπ_ker
  have hf_idem : (1 - ε) * (1 - ε) = 1 - ε := by linear_combination hε
  have hf_star : star (1 - ε) = 1 - ε := by simp [hε_star]
  obtain ⟨G, hG⟩ : ∃ G : Matrix n n R, G.map π = g'.val.val :=
    ⟨Matrix.of fun i j ↦ (hπ_surj (g'.val.val i j)).choose,
      by ext i j; exact (hπ_surj (g'.val.val i j)).choose_spec⟩
  have hX_off : (1 - ε) • (ε • G + (1 - ε) • (1 : Matrix n n R)) = (1 - ε) • 1 := by
    rw [smul_add, smul_smul, smul_smul, hf_idem, show (1 - ε) * ε = 0 by linear_combination -hε,
      zero_smul, zero_add]
  have hX_map : (ε • G + (1 - ε) • (1 : Matrix n n R)).map π = g'.val.val := by
    ext i j
    simp [← hG, hπε, Matrix.one_apply, apply_ite π]
  have hX : (ε • G + (1 - ε) • (1 : Matrix n n R))ᴴ * 1 * (ε • G + (1 - ε) • 1) = 1 := by
    refine matrix_eq_of_map_eq_of_corner_smul_eq π hπ_ker ?_ ?_
    · rw [map_conjTranspose_mul_mul π hπ_star, hX_map, one_map_ringHom]
      exact mem_U.mp g'.prop
    · calc (1 - ε) • ((ε • G + (1 - ε) • (1 : Matrix n n R))ᴴ * 1 * (ε • G + (1 - ε) • 1))
          = ((1 - ε) • (ε • G + (1 - ε) • (1 : Matrix n n R)))ᴴ *
              ((1 - ε) • (ε • G + (1 - ε) • (1 : Matrix n n R))) := by
            rw [conjTranspose_smul, hf_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hf_idem,
              Matrix.mul_one]
        _ = (1 - ε) • 1 := by
            rw [hX_off, conjTranspose_smul, hf_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              hf_idem, conjTranspose_one, Matrix.mul_one]
  exact ⟨U.of isUnit_one _ hX, Subtype.ext (Units.ext hX_map), hX_off⟩

end CornerAux

/-- Let `ε` be an idempotent of `R`, fixed by `star` and by `σ`, and `π : R → R'` a surjective ring
map with `π x = 0 ↔ ε * x = 0` that commutes with the involutions and carries `σ` to `σ'`. Let
`ε * u = u`, let `L` be the preimage of `L'` under `π`, stable under `σ`, and let every element of
`D'` be the image of an element of `D` that is `1` off `ε`. If the cocycles of `L'` split on the
support of `π u`, and every `σ'`-fixed characteristic polynomial of an element of `L'` has a root
`z'` (`New.IsNormRoot`) with `γ' ∈ L' → a' ∈ L'` whenever `a' * (π u • z')(γ')ᴴ = (π u • z')(γ')`,
then the cocycles of `L` split on the support of `u`, and the indicator of `L` and its pull-back
along any `j` form a matching pair. -/
lemma cocyclesSplit_and_isMatchingPair_of_corner {R R' n : Type} [CommRing R] [CommRing R']
    [StarRing R] [StarRing R'] [Fintype n] [DecidableEq n] {A : Type*}
    (π : R →+* R') (hπ_surj : Function.Surjective π) (hπ_star : ∀ x : R, π (star x) = star (π x))
    {ε u : R} (hε : ε * ε = ε) (hε_star : star ε = ε)
    (hπ_ker : ∀ x : R, π x = 0 ↔ ε * x = 0) (hεu : ε * u = u)
    {σ : R →+* R} {σ' : R' →+* R'} (hσ : ∀ x : R, σ (star x) = star (σ x))
    (hσ' : ∀ x : R', σ' (star x) = star (σ' x)) (hπσ : ∀ x : R, π (σ x) = σ' (π x))
    (hσε : σ ε = ε) {p : ℕ}
    {L : Subgroup (U (1 : Matrix n n R))} {L' : Subgroup (U (1 : Matrix n n R'))}
    (hLL' : ∀ g : U (1 : Matrix n n R), g ∈ L ↔ U.map π hπ_star (one_map_ringHom π) g ∈ L')
    (hL_tw : ∀ k ∈ L, mapEnd (n := n) (σ := σ) hσ k ∈ L)
    {D : Subgroup Rˣ} {D' : Subgroup R'ˣ}
    (hD : ∀ d' ∈ D', ∃ d ∈ D, π (d : R) = (d' : R') ∧ (1 - ε) * (d : R) = 1 - ε)
    (j : A → U (1 : Matrix n n R))
    (h_split : CocyclesSplit p (π u) L' (mapEnd hσ'))
    (h_root : ∀ g' ∈ L', g'.val.val.charpoly.map σ' = g'.val.val.charpoly →
      ∃ z' : Polynomial R', IsNormRoot n σ' p (π u) D' g'.val.val.charpoly z' ∧
        ∀ γ' a' : U (1 : Matrix n n R'), γ'.val.val.charpoly = g'.val.val.charpoly →
          IsRootQuotient γ' (π u • z') a'.val → γ' ∈ L' → a' ∈ L') :
    CocyclesSplit p u L (mapEnd hσ) ∧
    IsMatchingPair (A := A) hσ p u D j L (indicator L 1 ∘ j) (indicator L 1) := by
  classical
  have hf_idem : (1 - ε) * (1 - ε) = 1 - ε := by linear_combination hε
  have hf_star : star (1 - ε) = 1 - ε := by simp [hε_star]
  have hσf : σ (1 - ε) = 1 - ε := by simp [hσε]
  have hfu : (1 - ε) * u = 0 := by linear_combination -hεu
  have hσπ : σ'.comp π = π.comp σ := RingHom.ext fun x ↦ (hπσ x).symm
  let e : U (1 : Matrix n n R) →* U (1 : Matrix n n R') := U.map π hπ_star (one_map_ringHom π)
  have he_val (δ : U (1 : Matrix n n R)) : (e δ).val.val = δ.val.val.map π := rfl
  have he_cp (δ : U (1 : Matrix n n R)) :
      (e δ).val.val.charpoly = δ.val.val.charpoly.map π := Matrix.charpoly_map _ _
  have h_e_comm (δ : U (1 : Matrix n n R)) : e (mapEnd hσ δ) = mapEnd hσ' (e δ) :=
    Subtype.ext (Units.ext (by ext i j; exact hπσ _))
  have h_norm_mem {δ : U (1 : Matrix n n R)} : δ ∈ L → twistedNorm (mapEnd hσ) p δ ∈ L :=
    twistedNorm_mem (mapEnd hσ) p hL_tw
  refine ⟨fun s hs hN ↦ ?_, ?_, ?_⟩
  · -- The image of `s` has norm `1`, so it splits by some `t'`; lift `t'` to be `1` off `ε`.
    have h_norm : twistedNorm (mapEnd hσ') p (e s) = 1 := by
      rw [← map_twistedNorm (τ := mapEnd hσ) e h_e_comm, hN, map_one]
    obtain ⟨t', ht'_mem, ht'_off, ht'_on⟩ := h_split (e s) ((hLL' s).mp hs) h_norm
    obtain ⟨t, ht_map, ht_f⟩ :=
      exists_unitary_lift_of_corner π hπ_surj hπ_star hε hε_star hπ_ker t'
    have ht_map' : e t = t' := ht_map
    refine ⟨t, (hLL' t).mpr (ht_map ▸ ht'_mem), ?_, ?_⟩
    · refine matrix_eq_of_map_eq_of_corner_smul_eq π hπ_ker ?_ ?_
      · rw [map_smul_matrix, map_smul_matrix, ← he_val, ht_map', one_map_ringHom, map_sub,
          map_one]
        exact ht'_off
      · rw [smul_comm, ht_f, smul_comm]
    · refine matrix_eq_of_map_eq_of_corner_smul_eq π hπ_ker ?_ ?_
      · rw [map_smul_matrix, map_smul_matrix, ← he_val, one_map_ringHom, map_mul, map_mul,
          map_inv, h_e_comm, ht_map']
        exact ht'_on
      · rw [smul_smul, smul_smul, hfu, zero_smul, zero_smul]
  · -- the indicator of `L` is invariant under twisted conjugation by `L`
    simp +contextual [mul_mem_cancel_left, mul_mem_cancel_right, hL_tw, indicator]
  -- The polynomial is that of some `g`, which lies in `L` by the supports.
  rintro _ ⟨g, hg_supp, rfl⟩ hP
  have hg : g ∈ L := by
    rcases hg_supp with ⟨x, hx_supp, rfl⟩ | ⟨δ, hδ_supp, rfl⟩
    · simpa using hx_supp
    · exact h_norm_mem (by simpa using hδ_supp)
  have hg'_fix : (e g).val.val.charpoly.map σ' = (e g).val.val.charpoly := by
    rw [he_cp, Polynomial.map_map, hσπ, ← Polynomial.map_map, hP]
  obtain ⟨z', hz'_root, hz'_mem⟩ := h_root (e g) ((hLL' g).mp hg) hg'_fix
  obtain ⟨z, hz_map, hz_f⟩ := exists_polynomial_lift_of_corner π hπ_surj hε hπ_ker z'
  have he_cp_eq {γ : U (1 : Matrix n n R)} (hγ : γ.val.val.charpoly = g.val.val.charpoly) :
      (e γ).val.val.charpoly = (e g).val.val.charpoly := by rw [he_cp, he_cp, hγ]
  refine ⟨z, ⟨?_, fun γ hγ ↦ ?_⟩, fun γ a hγ ha ↦
    indicator_comp_eq_and_inv_mul_mem_of_mem_imp_mem j h_norm_mem fun hγL ↦
      (hLL' a).mpr (hz'_mem (e γ) (e a) (he_cp_eq hγ) ?_ ((hLL' γ).mp hγL))⟩
  · -- `z` is `1` off `u`
    refine polynomial_eq_of_map_eq_of_corner_mul_eq π hπ_ker ?_ ?_
    · rw [Polynomial.map_smul, Polynomial.map_smul, hz_map, Polynomial.map_one, map_sub, map_one]
      exact hz'_root.1
    · rw [mul_smul_comm, mul_smul_comm, hz_f, mul_one]
  · obtain ⟨h_det', h_quot'⟩ := hz'_root.2 (e γ) (he_cp_eq hγ)
    refine ⟨fun m A hA ↦ ?_, ?_⟩
    · -- the determinant of `z(A)` is the lift in `D` of the determinant of `z'(π A)`
      have hA' : aeval (A.map π) (e g).val.val.charpoly = 0 := by
        rw [he_cp, ← map_aeval_matrix, hA]
        simp
      obtain ⟨d', hd', hd'_eq⟩ := h_det' m (A.map π) hA'
      obtain ⟨d, hd, hd_map, hd_f⟩ := hD d' hd'
      refine ⟨d, hd, eq_of_map_eq_of_corner_mul_eq π hπ_ker ?_ ?_⟩
      · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix, hz_map]
        exact hd_map.trans hd'_eq
      · rw [mul_det_eq_of_smul_eq_smul_one hf_idem (smul_aeval_eq_smul_one_of_C_mul_eq hz_f A)]
        exact hd_f
    · -- the norm of `z` at `γ`: its image is the norm of `z'`, and off `ε` both sides are `1`
      have hW_map : (twistedNorm (Polynomial.map σ) p z).map π =
          twistedNorm (Polynomial.map σ') p z' := by
        have h_comm (Q : R[X]) : (Polynomial.mapRingHom π : R[X] →* R'[X]) (Q.map σ) =
            Polynomial.map σ' ((Polynomial.mapRingHom π : R[X] →* R'[X]) Q) := by
          simp [Polynomial.map_map, hσπ]
        have h_tw := map_twistedNorm (Polynomial.mapRingHom π : R[X] →* R'[X]) h_comm p z
        simpa [hz_map] using h_tw
      have hW_f : (1 - ε) • aeval γ.val.val (twistedNorm (Polynomial.map σ) p z) =
          (1 - ε) • (1 : Matrix n n R) :=
        smul_aeval_eq_smul_one_of_C_mul_eq (C_mul_twistedNorm_map_eq hσf hz_f p) _
      have ha_map : (1 + u • (γ.val.val - 1)).map π = 1 + π u • ((e γ).val.val - 1) := by
        rw [Matrix.map_add _ (map_add π), map_smul_matrix, Matrix.map_sub _ (map_sub π),
          one_map_ringHom, he_val]
      have ha_f : (1 - ε) • (1 + u • (γ.val.val - 1)) = (1 - ε) • (1 : Matrix n n R) := by
        rw [smul_add, smul_smul, hfu, zero_smul, add_zero]
      refine matrix_eq_of_map_eq_of_corner_smul_eq π hπ_ker ?_ ?_
      · rw [Matrix.map_mul, conjTranspose_map π hπ_star, map_aeval_matrix, hW_map, ha_map,
          ← he_val]
        exact h_quot'
      · calc (1 - ε) • ((1 + u • (γ.val.val - 1)) *
              (aeval γ.val.val (twistedNorm (Polynomial.map σ) p z))ᴴ)
            = ((1 - ε) • (1 + u • (γ.val.val - 1))) *
              ((1 - ε) • aeval γ.val.val (twistedNorm (Polynomial.map σ) p z))ᴴ := by
              rw [conjTranspose_smul, hf_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                hf_idem]
          _ = (1 - ε) • aeval γ.val.val (twistedNorm (Polynomial.map σ) p z) := by
              rw [ha_f, hW_f, conjTranspose_smul, hf_star, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, hf_idem, conjTranspose_one, Matrix.mul_one]
  · -- the image under `π` of the relation for `a` is the relation for `e a`
    have h_map := congrArg (fun X : Matrix n n R ↦ X.map π) ha
    rw [Matrix.map_mul, conjTranspose_map π hπ_star, map_aeval_matrix, Polynomial.map_smul,
      hz_map] at h_map
    exact h_map

end New

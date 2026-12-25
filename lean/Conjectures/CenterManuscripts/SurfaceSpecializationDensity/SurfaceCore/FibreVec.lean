import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.FibreCore
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.FibreVieta

/-!
# Fibre: products of powers of several words

Vector form of `orbit_period` / `orbit_period_data` and of `fibre_core` / `fibre_of_F`.
The word is `wvec h n = h_0 ^ n_0 h_1 ^ n_1 ⋯ h_(N-1) ^ n_(N-1)`.

Method: a word `w` acting near the centre is represented (`WRep`) by a substitution
endomorphism `τ` of `ℤ[X_0, X_1, X_2]`; concatenation of words corresponds to composition of
substitutions (`WRep_append`), so powers correspond to powers (`WRep_wpow`).  If the matrix of
`h j` is the identity modulo `p`, its substitution is the identity modulo `p`, and `iter_congr`
gives the congruence of the powers; congruences modulo `p ^ c` are stable under composition.
-/

namespace SurfaceCore

/-- `h_0^{n_0} h_1^{n_1} ⋯ h_{N-1}^{n_{N-1}}`（列表中靠右的先作用）。 -/
def wvec {N : ℕ} (h : Fin N → List (Fin 3)) (n : Fin N → ℕ) : List (Fin 3) :=
  (List.finRange N).flatMap (fun j => wpow (h j) (n j))

theorem wvec_single {N : ℕ} (h : Fin N → List (Fin 3)) (i : Fin N) :
    wvec h (Pi.single i 1) = h i := by
  have key : ∀ L : List (Fin N), L.Nodup →
      L.flatMap (fun j => wpow (h j) ((Pi.single i 1 : Fin N → ℕ) j)) =
        if i ∈ L then h i else [] := by
    intro L hL
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, ih hL.2]
      by_cases hji : j = i
      · subst hji
        simp [hL.1, wpow]
      · have hne : i ≠ j := fun h' => hji h'.symm
        simp [hji, hne, wpow]
  rw [wvec, key _ (List.nodup_finRange N)]
  simp

section Rep

/-- The substitution `τ` represents the word `w` near the centre:
`w (cen + σ z) = cen + σ (τ X_0, τ X_1, τ X_2)(z)`. -/
def WRep (K a b c α β γ σ : ℤ) (w : List (Fin 3))
    (τ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ) : Prop :=
  ∀ z : Fin 3 → ℤ, act K a b c w (pt α β γ σ z) =
    pt α β γ σ (fun i => MvPolynomial.eval z (τ (MvPolynomial.X i)))

theorem eval_ringHom (τ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ) (z : Fin 3 → ℤ)
    (Q : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.eval z (τ Q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (τ (MvPolynomial.X i))) Q := by
  have : (MvPolynomial.eval z).comp τ =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (τ (MvPolynomial.X i))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,
        show (MvPolynomial.C r : MvPolynomial (Fin 3) ℤ) = (r : MvPolynomial (Fin 3) ℤ) from
          eq_intCast _ r, map_intCast, map_intCast, map_intCast]
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.eval_X]
  exact congrArg (fun F => F Q) this

variable {K a b c α β γ σ : ℤ}

theorem WRep_congr {w : List (Fin 3)} {τ τ' : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ}
    (hw : WRep K a b c α β γ σ w τ) (hτ : ∀ Q, τ Q = τ' Q) : WRep K a b c α β γ σ w τ' := by
  intro z
  rw [hw z]
  congr 1
  funext i
  rw [hτ]

theorem WRep_nil : WRep K a b c α β γ σ [] (RingHom.id _) := by
  intro z
  rw [act_nil]
  congr 1
  funext i
  simp

theorem WRep_append {u v : List (Fin 3)}
    {τu τv : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ}
    (hu : WRep K a b c α β γ σ u τu) (hv : WRep K a b c α β γ σ v τv) :
    WRep K a b c α β γ σ (u ++ v) (τv.comp τu) := by
  intro z
  rw [act_append, hv z, hu]
  congr 1
  funext i
  rw [RingHom.comp_apply, eval_ringHom τv z]

theorem WRep_wpow {h : List (Fin 3)} {τ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ}
    (hh : WRep K a b c α β γ σ h τ) (m : ℕ) : WRep K a b c α β γ σ (wpow h m) (τ ^ m) := by
  induction m with
  | zero =>
    exact WRep_congr WRep_nil (fun Q => by rw [RingHom.coe_pow]; rfl)
  | succ m ih =>
    refine WRep_congr (WRep_append hh ih) (fun Q => ?_)
    rw [RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_pow, Function.iterate_succ_apply]

end Rep

section Period

open Matrix

/-- A single word: its substitution, and the substitution is the identity modulo `p`
when the matrix of the word is (extracted from the proof of `orbit_period`). -/
theorem word_rep (K a b c α β γ σ : ℤ) (hK : σ ^ 2 ∣ K - 1)
    (ha : σ ^ 2 ∣ a - (2 * α - β * γ)) (hb : σ ^ 2 ∣ b - (2 * β - α * γ))
    (hc : σ ^ 2 ∣ c - (2 * γ - α * β)) (p : ℕ) (hpσ : (p : ℤ) ∣ σ) (h : List (Fin 3)) :
    ∃ τ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ, WRep K a b c α β γ σ h τ ∧
      ((∀ r s, (p : ℤ) ∣ Mw α β γ h r s - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s) →
        ∀ Q, PDvd p 1 (τ Q - Q)) := by
  classical
  obtain ⟨k, hk⟩ := hK
  obtain ⟨a1, ha1⟩ := ha
  obtain ⟨b1, hb1⟩ := hb
  obtain ⟨c1, hc1⟩ := hc
  set A := MvPolynomial (Fin 3) ℤ
  let φ : ℤ →+* A := Int.castRingHom A
  obtain ⟨ψ, hψ⟩ := act_local (φ K) (φ a) (φ b) (φ c) (φ α) (φ β) (φ γ) (φ σ)
    (φ k) (φ a1) (φ b1) (φ c1)
    (by have hh := congrArg φ hk
        simp only [map_sub, map_mul, map_pow, map_one] at hh
        linear_combination hh)
    (by have hh := congrArg φ ha1
        simp only [map_sub, map_mul, map_pow, map_ofNat] at hh ⊢
        linear_combination hh)
    (by have hh := congrArg φ hb1
        simp only [map_sub, map_mul, map_pow, map_ofNat] at hh ⊢
        linear_combination hh)
    (by have hh := congrArg φ hc1
        simp only [map_sub, map_mul, map_pow, map_ofNat] at hh ⊢
        linear_combination hh)
    h (fun i => MvPolynomial.X i)
  set G : Fin 3 → A := fun j => linW (φ α) (φ β) (φ γ) h (fun i => MvPolynomial.X i) j
    + φ σ * ψ j with hG
  let Gf : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun y j => MvPolynomial.eval y (G j)
  have hstep : ∀ z : Fin 3 → ℤ, act K a b c h (pt α β γ σ z) = pt α β γ σ (Gf z) := by
    intro z
    have hm := act_map (MvPolynomial.eval z) (φ K) (φ a) (φ b) (φ c) h
      (pt (φ α) (φ β) (φ γ) (φ σ) (fun i => MvPolynomial.X i))
    rw [hψ] at hm
    have e1 : ∀ u : ℤ, MvPolynomial.eval z (φ u) = u := by intro u; simp [φ]
    simp only [e1] at hm
    have e2 : (fun j => MvPolynomial.eval z
        (pt (φ α) (φ β) (φ γ) (φ σ) (fun i => MvPolynomial.X i) j)) = pt α β γ σ z := by
      funext j; fin_cases j <;> simp [pt, φ]
    have e3 : (fun j => MvPolynomial.eval z (pt (φ α) (φ β) (φ γ) (φ σ) G j))
        = pt α β γ σ (Gf z) := by
      funext j; fin_cases j <;> simp [pt, φ, Gf]
    rw [e2] at hm
    rw [← hm, ← e3]
  let τ : A →+* A := (MvPolynomial.bind₁ G).toRingHom
  have hτX : ∀ i, τ (MvPolynomial.X i) = G i := by
    intro i; show MvPolynomial.bind₁ G (MvPolynomial.X i) = G i
    exact MvPolynomial.bind₁_X_right G i
  refine ⟨τ, ?_, ?_⟩
  · intro z
    rw [hstep z]
    congr 1
    funext i
    rw [hτX]
  intro hM
  have hGX : ∀ i, ∃ u : A, G i - MvPolynomial.X i = (p : A) * u := by
    intro i
    have hl := linW_eq_mulVec (R := A) α β γ h (fun i => MvPolynomial.X i)
    have e : G i - MvPolynomial.X i = (((Mw α β γ h - 1).map (Int.castRingHom A)) *ᵥ
        (fun i => MvPolynomial.X i)) i + φ σ * ψ i := by
      rw [hG]
      simp only
      rw [show (φ α) = (α : A) from rfl, show (φ β) = (β : A) from rfl,
        show (φ γ) = (γ : A) from rfl, hl, Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec,
        Pi.sub_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      ring
    rw [e]
    obtain ⟨σ', hσ'⟩ := hpσ
    choose v hv using hM
    refine ⟨∑ s, (v i s : A) * MvPolynomial.X s + (σ' : A) * ψ i, ?_⟩
    rw [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro s _
      rw [Matrix.map_apply, Matrix.sub_apply, hv i s]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      ring
    · rw [hσ']
      simp only [φ, eq_intCast, Int.cast_mul, Int.cast_natCast]
      ring
  have hmulp : ∀ (u v : A), PDvd p 1 u → PDvd p 1 (u * v) := by
    rintro u v ⟨u', rfl⟩
    exact ⟨u' * v, by rw [smul_mul_assoc]⟩
  have hmulp' : ∀ (u v : A), PDvd p 1 v → PDvd p 1 (u * v) := by
    intro u v hv'
    rw [mul_comm]; exact hmulp v u hv'
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C r => simpa [τ] using pdvd_zero (A := A) p 1
  | add P Q hP hQ =>
    rw [map_add, show τ P + τ Q - (P + Q) = (τ P - P) + (τ Q - Q) by ring]
    exact pdvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul, hτX, show τ P * G i - P * MvPolynomial.X i
      = (τ P - P) * G i + P * (G i - MvPolynomial.X i) by ring]
    apply pdvd_add (hmulp _ _ hP)
    apply hmulp'
    obtain ⟨u, hu⟩ := hGX i
    exact ⟨u, by rw [hu, pow_one, nsmul_eq_mul]⟩

/-- Integer form of the vector periodicity. -/
theorem orbit_period_vec_int (K a b c α β γ σ : ℤ) (hK : σ ^ 2 ∣ K - 1)
    (ha : σ ^ 2 ∣ a - (2 * α - β * γ)) (hb : σ ^ 2 ∣ b - (2 * β - α * γ))
    (hc : σ ^ 2 ∣ c - (2 * γ - α * β)) (p : ℕ) (hpσ : (p : ℤ) ∣ σ) {N : ℕ}
    (h : Fin N → List (Fin 3))
    (hM : ∀ j r s, (p : ℤ) ∣ Mw α β γ (h j) r s - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s)
    (e : ℕ) (n n' : Fin N → ℕ) (hn : ∀ j, n j ≡ n' j [MOD p ^ e]) (y : Fin 3 → ℤ) (j : Fin 3) :
    σ * (p : ℤ) ^ (1 + e) ∣ act K a b c (wvec h n) (pt α β γ σ y) j
      - act K a b c (wvec h n') (pt α β γ σ y) j := by
  choose τ hτR hτp using fun k => word_rep K a b c α β γ σ hK ha hb hc p hpσ (h k)
  have hτ : ∀ k Q, PDvd p 1 (τ k Q - Q) := fun k => hτp k (hM k)
  have hpw : ∀ k Q, PDvd p (1 + e) ((τ k ^ n k) Q - (τ k ^ n' k) Q) := by
    intro k Q
    have := iter_congr (le_refl 1) (τ k).toAddMonoidHom (hτ k) e (hn k) Q
    rw [RingHom.coe_pow, RingHom.coe_pow]
    exact this
  have key : ∀ L : List (Fin N), ∃ C C' : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ,
      WRep K a b c α β γ σ (L.flatMap (fun k => wpow (h k) (n k))) C ∧
      WRep K a b c α β γ σ (L.flatMap (fun k => wpow (h k) (n' k))) C' ∧
      ∀ Q, PDvd p (1 + e) (C Q - C' Q) := by
    intro L
    induction L with
    | nil =>
      exact ⟨RingHom.id _, RingHom.id _, WRep_nil, WRep_nil,
        fun Q => by simpa using pdvd_zero (A := MvPolynomial (Fin 3) ℤ) p (1 + e)⟩
    | cons k L ih =>
      obtain ⟨C, C', hC, hC', hCC⟩ := ih
      refine ⟨C.comp (τ k ^ n k), C'.comp (τ k ^ n' k), ?_, ?_, ?_⟩
      · rw [List.flatMap_cons]; exact WRep_append (WRep_wpow (hτR k) (n k)) hC
      · rw [List.flatMap_cons]; exact WRep_append (WRep_wpow (hτR k) (n' k)) hC'
      · intro Q
        rw [RingHom.comp_apply, RingHom.comp_apply,
          show C ((τ k ^ n k) Q) - C' ((τ k ^ n' k) Q) =
            C ((τ k ^ n k) Q - (τ k ^ n' k) Q) + (C ((τ k ^ n' k) Q) - C' ((τ k ^ n' k) Q)) by
            rw [map_sub]; abel]
        exact pdvd_add (pdvd_map C.toAddMonoidHom (hpw k Q)) (hCC _)
  obtain ⟨C, C', hC, hC', hCC⟩ := key (List.finRange N)
  obtain ⟨Z, hZ⟩ := hCC (MvPolynomial.X j)
  have hZ' := congrArg (MvPolynomial.eval y) hZ
  rw [map_sub, map_nsmul, nsmul_eq_mul] at hZ'
  rw [wvec, wvec, hC y, hC' y]
  have hptd : ∀ u v : Fin 3 → ℤ, pt α β γ σ u j - pt α β γ σ v j = σ * (u j - v j) := by
    intro u v
    fin_cases j <;> simp [pt] <;> ring
  have hd : pt α β γ σ (fun i => MvPolynomial.eval y (C (MvPolynomial.X i))) j
      - pt α β γ σ (fun i => MvPolynomial.eval y (C' (MvPolynomial.X i))) j
      = σ * (MvPolynomial.eval y (C (MvPolynomial.X j))
        - MvPolynomial.eval y (C' (MvPolynomial.X j))) := hptd _ _
  rw [hd, hZ']
  exact ⟨MvPolynomial.eval y Z, by push_cast; ring⟩

theorem orbit_period_vec (D : Data) (hK : D.S ^ 2 ∣ D.K - 1)
    (ha : D.S ^ 2 ∣ D.a - (2 * D.α - D.β * D.γ)) (hb : D.S ^ 2 ∣ D.b - (2 * D.β - D.α * D.γ))
    (hc : D.S ^ 2 ∣ D.c - (2 * D.γ - D.α * D.β)) (t : ℤ) (p : ℕ) (hpS : (p : ℤ) ∣ D.S.eval t)
    {N : ℕ} (h : Fin N → List (Fin 3))
    (hM : ∀ j r s, (p : ℤ) ∣ Mw (D.α.eval t) (D.β.eval t) (D.γ.eval t) (h j) r s
      - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s)
    (e : ℕ) (n n' : Fin N → ℕ) (hn : ∀ j, n j ≡ n' j [MOD p ^ e]) (j : Fin 3) :
    D.S.eval t * (p : ℤ) ^ (1 + e) ∣ (D.orb (wvec h n) j).eval t - (D.orb (wvec h n') j).eval t := by
  have ev : ∀ {f g : Polynomial ℤ}, f ∣ g → f.eval t ∣ g.eval t := by
    intro f g hfg
    obtain ⟨u, hu⟩ := hfg
    exact ⟨u.eval t, by rw [hu, Polynomial.eval_mul]⟩
  have hK' := ev hK
  have ha' := ev ha
  have hb' := ev hb
  have hc' := ev hc
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat] at hK' ha' hb' hc'
  have e1 := congrFun (orb_eval D t (wvec h n)) j
  have e2 := congrFun (orb_eval D t (wvec h n')) j
  rw [e1, e2]
  exact orbit_period_vec_int _ _ _ _ _ _ _ _ hK' ha' hb' hc' p hpS h hM e n n' hn _ j

end Period

section GlueVec

open Polynomial

/-- Vector form of `fibre_core`: the exponent `n` is a vector indexed by `κ`. -/
theorem fibre_core_vec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → ℤ[X]) (b : ι → ℕ) (δ : ι → κ → ℕ) (r : ι → ι → ℤ)
    (hbez : ∀ i j, i ≠ j → ∃ A B : ℤ[X], A * f i + B * f j = C (r i j))
    (E : (κ → ℕ) → ℤ[X]) (hdiv : ∀ i, f i ^ b i ∣ E (δ i))
    (t : ℤ) (hft : ∀ i, (f i).eval t ≠ 0)
    (hper : ∀ p : ℕ, p.Prime → ∀ i, ∃ μ : ℕ, ∀ n : κ → ℕ, (∀ j, n j ≡ δ i j [MOD p ^ μ]) →
      (p : ℤ) ^ (b i * ((f i).eval t).natAbs.factorization p) ∣ (E n).eval t - (E (δ i)).eval t) :
    ∃ n : κ → ℕ, (∏ i, (f i).eval t ^ b i) ∣ Rres r b * (E n).eval t := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp⟩
  set a : ι → ℤ := fun i => (f i).eval t with ha_def
  have hmax : ∀ p : ℕ, ∃ i : ι, ∀ j, (a j).natAbs.factorization p ≤ (a i).natAbs.factorization p := by
    intro p
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => (a j).natAbs.factorization p) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose I hI using hmax
  have hper' : ∀ p : ℕ, ∃ μ : ℕ, p.Prime → ∀ n : κ → ℕ, (∀ j, n j ≡ δ (I p) j [MOD p ^ μ]) →
      (p : ℤ) ^ (b (I p) * (a (I p)).natAbs.factorization p) ∣
        (E n).eval t - (E (δ (I p))).eval t := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨μ, hμ⟩ := hper p hp (I p)
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose μ hμ using hper'
  have hN : (∏ i, a i ^ b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hft i))
  have hcrt : ∀ k : κ, ∃ nk : ℕ, ∀ p ∈ (∏ i, a i ^ b i).natAbs.primeFactors,
      nk ≡ δ (I p) k [MOD p ^ μ p] :=
    fun k => crt_primes _ (fun p hp => Nat.prime_of_mem_primeFactors hp) μ (fun p => δ (I p) k)
  choose n hn using hcrt
  refine ⟨n, int_dvd_of_primes _ _ hN ?_⟩
  intro p hp
  by_cases hpN : p ∈ (∏ i, a i ^ b i).natAbs.primeFactors
  swap
  · have hnd : ¬ p ∣ (∏ i, a i ^ b i).natAbs := by
      intro hd
      exact hpN (Nat.mem_primeFactors.mpr ⟨hp, hd, Int.natAbs_ne_zero.mpr hN⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    exact one_dvd _
  set i := I p with hi_def
  have hpv : ∀ k, (p : ℤ) ^ ((a k).natAbs.factorization p) ∣ a k := fun k => ppart_dvd (a k) p
  have hE : (p : ℤ) ^ (b i * (a i).natAbs.factorization p) ∣ (E n).eval t := by
    have h1 := hμ p hp n (fun k => hn k p hpN)
    have h2 : (p : ℤ) ^ (b i * (a i).natAbs.factorization p) ∣ (E (δ i)).eval t := by
      obtain ⟨g, hg⟩ := hdiv i
      rw [hg, eval_mul, eval_pow]
      apply Dvd.dvd.mul_right
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd (hpv i) _
    have := dvd_add h1 h2
    rwa [sub_add_cancel] at this
  have hR : ∀ j ∈ Finset.univ.erase i,
      (p : ℤ) ^ (b j * (a j).natAbs.factorization p) ∣ r i j ^ b j := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    obtain ⟨A, B, hAB⟩ := hbez i j (Ne.symm hji)
    have hev := congrArg (eval t) hAB
    simp only [eval_add, eval_mul, eval_C] at hev
    have hvj : (p : ℤ) ^ ((a j).natAbs.factorization p) ∣ r i j := by
      rw [← hev]
      apply dvd_add
      · apply Dvd.dvd.mul_left
        exact dvd_trans (pow_dvd_pow _ (hI p j)) (hpv i)
      · exact Dvd.dvd.mul_left (hpv j) _
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hvj _
  rw [fac_prod a b hft p, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (Rres r b)]
  apply mul_dvd_mul hE
  exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ hR)
    (Finset.dvd_prod_of_mem (fun i' => ∏ j ∈ Finset.univ.erase i', r i' j ^ b j)
      (Finset.mem_univ i))

/-- Vector form of `fibre_of_F` (conclusion: the field `Good.fibre`). -/
theorem fibre_of_vec (D : Data) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : ℤ[X]) (m : ℕ) (f : ι → ℤ[X]) (b : ι → ℕ) (δ : ι → κ → ℕ) (r : ι → ι → ℤ)
    (hbez : ∀ i j, i ≠ j → ∃ A B : ℤ[X], A * f i + B * f j = C (r i j))
    (hfF : ∀ i, f i ∣ F) (hF : ∀ t : ℤ, F.eval t ≠ 0) (hbm : ∀ i, b i ≤ m)
    (wd : ℕ → (κ → ℕ) → List (Fin 3)) (E : ℕ → (κ → ℕ) → ℤ[X]) (cst : ℤ) (hcst : Rres r b ∣ cst)
    (hdiv : ∀ e i, f i ^ b i ∣ E e (δ i))
    (hper : ∀ (e : ℕ) (t : ℤ) (p : ℕ), p.Prime → ∃ μ : ℕ, ∀ i, ∀ n : κ → ℕ,
      (∀ j, n j ≡ δ i j [MOD p ^ μ]) →
      (p : ℤ) ^ (m * (F.eval t).natAbs.factorization p) ∣ (E e n).eval t - (E e (δ i)).eval t)
    (hbridge : ∀ (e : ℕ) (t : ℤ) (n : κ → ℕ), (∏ i, (f i).eval t ^ b i) ∣ cst * (E e n).eval t →
      ∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb (wd e n))) :
    ∀ (e : ℕ) (t : ℤ), ∃ w : List (Fin 3), ∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w) := by
  have hdvdt : ∀ (t : ℤ) i, (f i).eval t ∣ F.eval t := by
    intro t i
    obtain ⟨g, hg⟩ := hfF i
    rw [hg, eval_mul]
    exact Dvd.intro _ rfl
  have hft : ∀ (t : ℤ) i, (f i).eval t ≠ 0 := by
    intro t i h0
    apply hF t
    have := hdvdt t i
    rw [h0] at this
    exact zero_dvd_iff.mp this
  intro e t
  obtain ⟨n, hn⟩ := fibre_core_vec f b δ r hbez (E e) (hdiv e) t (hft t) (by
    intro p hp i
    obtain ⟨μ, hμ⟩ := hper e t p hp
    refine ⟨μ, fun n hn => ?_⟩
    refine dvd_trans (pow_dvd_pow _ ?_) (hμ i n hn)
    exact Nat.mul_le_mul (hbm i) (fac_le_of_dvd (hdvdt t i) (hF t) p))
  obtain ⟨u, hu⟩ := hcst
  have h2 : (∏ i, (f i).eval t ^ b i) ∣ cst * (E e n).eval t := by
    rw [hu, mul_comm (Rres r b) u, mul_assoc]
    exact Dvd.dvd.mul_left hn u
  exact ⟨wd e n, hbridge e t n h2⟩

end GlueVec

end SurfaceCore

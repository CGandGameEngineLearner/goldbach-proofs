import Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningRationalityV2.Structure

namespace LocalV2

open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open Submodule

section Operators

open Polynomial

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

theorem Flat.laurent (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (g : bigU σ n) (φ : V →ₗ[ℂ] ℂ) :
    Laurent (Fintype.card k) (fun s => φ (f s g)) := by
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨m, a, h, he, u, hu, v, hv, rfl⟩ := iwasawa_levi hdeg hσ hn g
  let j := WithTop.untop (HahnSeries.orderTop (Algebra.norm (LaurentSeries k) (a : K)))
    (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))
  let b := ((↑(n+1 : ℕ) : ℂ)/2)
  have hpos : 0 < absK k a := by
    change 0 < (Fintype.card k : ℝ) ^ (-j)
    positivity
  have hx : (absK k a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨j, C ((ψ a : ℂ) * ((absK k a : ℂ)^b) * φ (τ h (f 0 v))), ?_⟩
  intro s
  dsimp only
  rw [hf.2.1 s m a h he u hu, hf.2.2 s 0 v hv, map_smul, smul_eq_mul,
    Complex.cpow_add _ _ hx, eval_C, show (absK k a : ℂ) ^ s =
      parameter (Fintype.card k) s ^ j from parameter_zpow hq j s]
  unfold b
  ring

noncomputable def weight {G : Type} [Group G] (C N L : Subgroup G) (g : G) : ℂ :=
  let N₀ := C.comap N.subtype
  let D := fiber N L g
  (Nat.card (D ⧸ (N₀.subgroupOf D)) : ℂ) / (Nat.card (N₀ ⧸ (D.subgroupOf N₀)) : ℂ)

noncomputable def integrand (L : Subgroup (bigU σ n)) (w g : bigU σ n)
    (f : ℂ → bigU σ n → V) (s : ℂ) (i : unip σ n ⧸ fiber (unip σ n) L g) : V :=
  weight (bigK σ n) (unip σ n) L g • f s (w * (Quotient.out i).val * g)

def TailLaw (q : ℕ) (a : ℂ) {ι : Type} (F : ℂ → ι → V) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (p : ι → ι) (e : ι ≃ ι × Fin d), (∀ i, (e i).1 = p i) ∧
    ∃ o, p o = o ∧ (∀ x, ∃ j : ℕ, p^[j] x = o) ∧
    ∃ t : Finset ι, ∀ s i, i ∉ t → F s i = (a * parameter q s ^ 4 / d) • F s (p i)

def Intertwines (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (w : bigU σ n)
    (ψ : Kˣ →* ℂˣ) (Q : Polynomial ℂ) (M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V) : Prop :=
  ∀ f, Flat τ ψ f →
    (∃ L : Subgroup (bigU σ n), L ≤ bigK σ n ∧ (L.subgroupOf (bigK σ n)).FiniteIndex ∧
      (∀ s g, ∀ l ∈ L, f s (g*l) = f s g) ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → ∀ g : bigU σ n,
        let D := fiber (unip σ n) L g
        let vol := weight (bigK σ n) (unip σ n) L g
        ∀ φ : V →ₗ[ℂ] ℂ,
          Summable (fun i : unip σ n ⧸ D => vol * φ (f s (w * (Quotient.out i).val * g))) ∧
          φ (M f s g) = ∑' i : unip σ n ⧸ D, vol * φ (f s (w * (Quotient.out i).val * g))) ∧
    (∀ g : bigU σ n, ∀ φ : V →ₗ[ℂ] ℂ,
      ∃ (j : ℤ) (P : Polynomial ℂ),
        (∀ s : ℂ, Q.eval (parameter (Fintype.card k) s) ≠ 0 →
          φ (M f s g) = parameter (Fintype.card k) s ^ j *
            (P.eval (parameter (Fintype.card k) s) / Q.eval (parameter (Fintype.card k) s))) ∧
        (∀ s₀ : ℂ, s₀.re = 0 → Q.rootMultiplicity (parameter (Fintype.card k) s₀) ≤
          P.rootMultiplicity (parameter (Fintype.card k) s₀) + 1))

theorem intertwines_of_tail
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (w : bigU σ n) {Q : Polynomial ℂ} {a : ℂ} (ha : ‖a‖ = 1) (hd : factor a ∣ Q)
    (hsimple : ∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1)
    (ht : ∀ f, Flat τ ψ f → ∃ L : Subgroup (bigU σ n), L ≤ bigK σ n ∧
      (L.subgroupOf (bigK σ n)).FiniteIndex ∧ (∀ s g, ∀ l ∈ L, f s (g*l) = f s g) ∧
      ∀ g, TailLaw (Fintype.card k) a (integrand L w g f)) :
    ∃ M, Intertwines τ w ψ Q M := by
  classical
  have hq := Fintype.one_lt_card (α := k)
  have hfirst (f) (hf : Flat τ ψ f) := ht f hf
  choose L hL hfi hfix htail using hfirst
  have hpoint (f) (hf : Flat τ ψ f) (g : bigU σ n) :
      ∃ A : ℂ → V,
        (∀ s : ℂ, 0 < s.re → ∀ φ : V →ₗ[ℂ] ℂ,
          HasSum (fun i => φ (integrand (L f hf) w g f s i)) (φ (A s))) ∧
        ∀ φ : V →ₗ[ℂ] ℂ, ∃ (j : ℤ) (P : Polynomial ℂ),
          ∀ s, Q.eval (parameter (Fintype.card k) s) ≠ 0 →
          φ (A s) = parameter (Fintype.card k) s ^ j *
            (P.eval (parameter (Fintype.card k) s) / Q.eval (parameter (Fintype.card k) s)) := by
    obtain ⟨d, hd0, p, e, he, o, ho, hp, t, ht'⟩ := htail f hf g
    let F := integrand (L f hf) w g f
    refine ⟨annularValue (Fintype.card k) d a p t F, ?_, ?_⟩
    · exact fun s hs φ => annular_hasSum hq hd0 ha e he ho hp t F s hs (ht' s) φ
    · intro φ
      refine annular_rational hq a p t F φ ?_ hd
      intro i
      simp only [F, integrand, map_smul, smul_eq_mul]
      exact (Laurent.const _ _).mul (hf.laurent hdeg hσ hn _ φ) hq
  choose A hA hP using hpoint
  let M := fun f s g => if hf : Flat τ ψ f then A f hf g s else 0
  refine ⟨M, ?_⟩
  intro f hf
  constructor
  · refine ⟨L f hf, hL f hf, hfi f hf, hfix f hf, 0, ?_⟩
    intro s hs g D vol φ
    have h := hA f hf g s hs φ
    simp only [integrand, map_smul, smul_eq_mul] at h
    simp only [M, dite_eq_left hf]
    exact ⟨h.summable, h.tsum_eq.symm⟩
  · intro g φ
    obtain ⟨j, P, he⟩ := hP f hf g φ
    exact ⟨j, P, by simpa only [M, dite_eq_left hf] using he, fun _ _ => hsimple _ _⟩

end Operators

section Contraction

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem quotient_contraction (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d) :
    ∃ E : (G ⧸ D) ≃ (G ⧸ D) × Fin d, ∀ x : G, (E x).1 = (e x : G ⧸ D) := by
  let H := D.map e.toMonoidHom
  have hrel (x y : G) : QuotientGroup.leftRel D x y ↔ QuotientGroup.leftRel H (e x) (e y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem e.injective).symm
  let A : (G ⧸ D) ≃ (G ⧸ H) := Quotient.congr e.toEquiv hrel
  have hj : Nat.card (D ⧸ H.subgroupOf D) = d := hi
  have : Finite (D ⧸ H.subgroupOf D) := Nat.finite_of_card_ne_zero (hj.trans_ne hd.ne')
  let B := Finite.equivFinOfCardEq hj
  exact ⟨(A.trans (Subgroup.quotientEquivProdOfLE he)).trans
    (Equiv.prodCongr (Equiv.refl _) B), fun _ => rfl⟩

theorem tail_of_contraction (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d)
    (hc : ∀ x, ∃ j : ℕ, e^[j] x ∈ D) {q : ℕ} {a : ℂ} (F : ℂ → G ⧸ D → V)
    (t : Finset (G ⧸ D)) (ht : ∀ (s : ℂ) (x : G), (x : G ⧸ D) ∉ t →
      F s x = (a * parameter q s ^ 4 / d) • F s (e x)) : TailLaw q a F := by
  obtain ⟨E, hE⟩ := quotient_contraction D e he hi hd
  let p := fun x => (E x).1
  have h (x : G) : p x = (e x : G ⧸ D) := hE x
  refine ⟨d, hd, p, E, fun _ => rfl, ((1 : G) : G ⧸ D), by rw [h, map_one], ?_, t, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨j, hj⟩ := hc x
      have hit (m : ℕ) : p^[m] (x : G ⧸ D) = (e^[m] x : G ⧸ D) := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]
      refine ⟨j, ?_⟩
      rw [hit, QuotientGroup.eq, mul_one]
      exact D.inv_mem hj
  · intro s i
    induction i using QuotientGroup.induction_on with
    | _ x => rw [h]; exact ht s x

theorem TailLaw.transport {ι κ : Type} {q : ℕ} {a : ℂ} {F : ℂ → ι → V}
    (h : TailLaw q a F) (E : κ ≃ ι) (A : ℂ → V →ₗ[ℂ] V)
    (B : ℂ → κ → V) (he : ∀ s i, B s i = A s (F s (E i))) : TailLaw q a B := by
  classical
  obtain ⟨d, hd, p, e, he', o, ho, hp, t, ht⟩ := h
  let r := fun i => E.symm (p (E i))
  refine ⟨d, hd, r, (E.trans e).trans (Equiv.prodCongr E.symm (Equiv.refl _)),
    ?_, E.symm o, ?_, ?_, t.image E.symm, ?_⟩
  · intro i
    exact congrArg E.symm (he' (E i))
  · simp only [r, E.apply_symm_apply, ho]
  · intro i
    obtain ⟨j, hj⟩ := hp (E i)
    have hit (n : ℕ) : E (r^[n] i) = p^[n] (E i) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [r, E.apply_symm_apply, ih]
    exact ⟨j, E.injective (by rw [hit, hj, E.apply_symm_apply])⟩
  · intro s i hi
    have hn : E i ∉ t := fun hmem => hi (Finset.mem_image.mpr ⟨E i, hmem, E.symm_apply_apply _⟩)
    rw [he, ht _ _ hn, map_smul, he]
    simp only [r, E.apply_symm_apply]

theorem TailLaw.smul {ι : Type} {q : ℕ} {a : ℂ} {F : ℂ → ι → V}
    (h : TailLaw q a F) (c : ℂ) : TailLaw q a (fun s i => c • F s i) :=
  h.transport (Equiv.refl _) (fun _ => c • LinearMap.id) _ (fun _ _ => rfl)

end Contraction

section Normalizer

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

def Weyl (w : bigU σ n) : Prop := ∀ i j, w.val.val i j =
  if (i.val = 0 ∧ j.val = n+1) ∨ (i.val = n+1 ∧ j.val = 0) ∨
    (0 < i.val ∧ i.val < n+1 ∧ i = j) then 1 else 0

theorem Weyl.two {w : bigU σ 0} (hw : Weyl w) : w.val.val = !![0,1;1,0] := by
  ext i j
  rw [hw]
  fin_cases i <;> fin_cases j <;> simp

theorem Weyl.three {w : bigU σ 1} (hw : Weyl w) :
    w.val.val = !![0,0,1;0,1,0;1,0,0] := by
  ext i j
  rw [hw]
  fin_cases i <;> fin_cases j <;> simp

theorem Weyl.inv (hn : n < 2) {w : bigU σ n} (hw : Weyl w) : w⁻¹ = w := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  apply Units.ext
  change w.val.val * w.val.val = 1
  interval_cases n
  · rw [hw.two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hw.three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem Weyl.compact (hn : n < 2) {w : bigU σ n} (hw : Weyl w) : w ∈ bigK σ n := by
  interval_cases n
  · obtain ⟨v, hv, he⟩ := swap_two σ
    have h : w = v := Subtype.ext (Units.ext (hw.two.trans he.symm))
    exact h.symm ▸ hv
  · obtain ⟨v, hv, he⟩ := swap_three σ
    have h : w = v := Subtype.ext (Units.ext (hw.three.trans he.symm))
    exact h.symm ▸ hv

theorem Levi.diagonal_eq (hn : n < 2) {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n}
    (he : Levi m a h) : m.val.val = diagonal (fun i => m.val.val i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hij]
    apply he.2.2.2
    omega

theorem parabolic_of_diagonal {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) : m ∈ parabolic σ n := by
  apply Subgroup.subset_closure
  intro i hi
  rw [he]
  exact diagonal_apply_ne _ (fun e => by subst i; exact Nat.lt_irrefl 0 hi)

theorem Weyl.conj_parabolic (hn : n < 2) {w m : bigU σ n} (hw : Weyl w)
    {a : Kˣ} {h : smallGroup σ n} (hm : Levi m a h) :
    w * m * w⁻¹ ∈ parabolic σ n := by
  rw [hw.inv hn]
  apply Subgroup.subset_closure
  intro i hi
  change (w.val.val * m.val.val * w.val.val) i 0 = 0
  rw [hm.diagonal_eq hn]
  interval_cases n
  · rw [hw.two]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    · rw [Matrix.mul_apply]; simp only [mul_diagonal]; simp [Fin.sum_univ_two]
  · rw [hw.three]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    · rw [Matrix.mul_apply]; simp only [mul_diagonal]; simp [Fin.sum_univ_three]
    · rw [Matrix.mul_apply]; simp only [mul_diagonal]; simp [Fin.sum_univ_three]

theorem diagonal_inverse {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) :
    (m⁻¹).val.val = diagonal (fun i => (d i)⁻¹) := by
  have hnz (i) : d i ≠ 0 := by
    have hu := congrArg (fun A => A i i) m.val.val_inv
    change (m.val.val * m.val.inv) i i = (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i i at hu
    rw [he, diagonal_mul, Matrix.one_apply_eq] at hu
    exact left_ne_zero_of_mul (hu.trans_ne one_ne_zero)
  have hprod : m.val.val * diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [he, diagonal_mul_diagonal]
    simp [hnz, diagonal_one]
  change m.val.inv = _
  calc
    _ = m.val.inv * (m.val.val * diagonal (fun i => (d i)⁻¹)) := by rw [hprod, mul_one]
    _ = _ := by rw [← mul_assoc, m.val.inv_val, one_mul]

theorem conjugate_root (hn : n < 2) {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) {u : bigU σ n} (hu : u ∈ unip σ n) :
    m * u * m⁻¹ ∈ unip σ n := by
  have hm := parabolic_of_diagonal he
  induction hu using Subgroup.closure_induction with
  | mem u h =>
    obtain ⟨hp, hd, _⟩ := h
    apply Subgroup.subset_closure
    refine ⟨(parabolic σ n).mul_mem ((parabolic σ n).mul_mem hm hp)
      ((parabolic σ n).inv_mem hm), ?_, fun i j hij => by omega⟩
    intro i
    change (m.val.val * u.val.val * (m⁻¹).val.val) i i = 1
    have hprod := congrArg (fun A => A i i) m.val.val_inv
    change (m.val.val * (m⁻¹).val.val) i i = (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i i at hprod
    rw [he, diagonal_mul, Matrix.one_apply_eq] at hprod
    rw [he, diagonal_inverse he, mul_diagonal, diagonal_mul, hd, mul_one]
    rw [diagonal_inverse he, diagonal_apply_eq] at hprod
    exact hprod
  | one => simp
  | mul u v _ _ h₁ h₂ =>
    rw [show m * (u*v) * m⁻¹ = (m*u*m⁻¹)*(m*v*m⁻¹) by group]
    exact (unip σ n).mul_mem h₁ h₂
  | inv u _ h =>
    rw [show m * u⁻¹ * m⁻¹ = (m*u*m⁻¹)⁻¹ by group]
    exact (unip σ n).inv_mem h

theorem Levi.normalizes (hn : n < 2) {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n}
    (hm : Levi m a h) : m ∈ Subgroup.normalizer (unip σ n : Set (bigU σ n)) := by
  have he := hm.diagonal_eq hn
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨fun h => conjugate_root hn he h, fun hu => ?_⟩
  have h' := conjugate_root hn (diagonal_inverse he) hu
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using h'

end Normalizer

section Transport

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

/-- Compact-side contraction suffices for all translates. The volume is
inserted only after transport, so it need not be nonzero in this argument. -/
theorem Flat.tail_transport (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w : bigU σ n} (hw : Weyl w)
    {L : Subgroup (bigU σ n)} (hL : ∀ s g, ∀ l ∈ L, f s (g*l) = f s g)
    {a : ℂ} (h : ∀ v ∈ bigK σ n, TailLaw (Fintype.card k) a
      (fun s (i : unip σ n ⧸ fiber (unip σ n) L v) => f s (w * (Quotient.out i).val * v)))
    (g : bigU σ n) : TailLaw (Fintype.card k) a (integrand L w g f) := by
  obtain ⟨m, b, h₁, he, u, hu, v, hv, rfl⟩ := iwasawa_levi hdeg hσ hn g
  obtain ⟨E, hE⟩ := reindex (unip σ n) L w m v ⟨u, hu⟩ (he.normalizes hn)
  obtain ⟨m', b', h', he', _, u', hu', hmu⟩ :=
    split_parabolic hdeg hn (hw.conj_parabolic hn he)
  let A := fun s : ℂ =>
    ((ψ b' : ℂ) * ((absK k b' : ℂ) ^ (s + ((↑(n+1 : ℕ) : ℂ) / 2)))) • (τ h').toLinearMap
  have h' := (h v hv).transport E A
    (fun s i => f s (w * (Quotient.out i).val * (m*u*v))) (by
      intro s i
      change f s (w * (Quotient.out i).val * (m * (⟨u, hu⟩ : unip σ n).val * v)) = _
      rw [hE (f s) (hL s), hmu, hf.2.1 _ _ _ _ he' u' hu']
      rfl)
  exact h'.smul (weight (bigK σ n) (unip σ n) L (m*u*v))

theorem intertwines_of_compact_tail (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w : bigU σ n} (hw : Weyl w)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hs : SmoothAt k ψ c)
    {Q : Polynomial ℂ} {a : ℂ} (ha : ‖a‖ = 1) (hd : factor a ∣ Q)
    (hsimple : ∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1)
    (ht : ∀ f, Flat τ ψ f → ∀ l : ℕ, 1 ≤ l →
      (∀ s g, ∀ u ∈ congruence σ n (tpow k K l), f s (g*u) = f s g) →
      ∀ v ∈ bigK σ n, TailLaw (Fintype.card k) a
        (fun s (i : unip σ n ⧸ fiber (unip σ n) (congruence σ n (tpow k K l)) v) =>
          f s (w * (Quotient.out i).val * v))) :
    ∃ M, Intertwines τ w ψ Q M := by
  refine intertwines_of_tail hdeg hσ hn w ha hd hsimple ?_
  intro f hf
  obtain ⟨l, hl, hi, hL⟩ := hf.open_stabilizer ho hdeg hσ hn hscalar hc hc0 hsc hs
  exact ⟨_, congruence_le _ _ _, hi, hL,
    hf.tail_transport hdeg hσ hn hw hL (ht f hf l hl hL)⟩

end Transport

section Shape

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem parabolic_below {g : bigU σ 1} (hg : g ∈ parabolic σ 1) :
    g.val.val 2 1 = 0 := by
  have he (j) := congrArg (fun A => A 0 j) (preserves σ (form 1 K) g.property)
  have h₁ := he 1
  have h₂ := he 2
  have hc := parabolic_col hg 1 (by decide)
  have hd := parabolic_col hg 2 (by decide)
  simp [form, Matrix.mul_apply, Fin.sum_univ_three, hc, hd] at h₁ h₂
  exact h₁.resolve_left (σ.map_ne_zero_iff.mp (left_ne_zero_of_mul (h₂.trans_ne one_ne_zero)))

theorem parabolic_mul_diag (hn : n < 2) {g h : bigU σ n}
    (hg : g ∈ parabolic σ n) (hh : h ∈ parabolic σ n) (i : Fin (n+2)) :
    (g*h).val.val i i = g.val.val i i * h.val.val i i := by
  change (g.val.val * h.val.val) i i = _
  interval_cases n
  · have h₁ := parabolic_col hg 1 (by decide)
    have h₂ := parabolic_col hh 1 (by decide)
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]
  · have h₁ := parabolic_col hg 1 (by decide)
    have h₂ := parabolic_col hh 1 (by decide)
    have h₃ := parabolic_col hg 2 (by decide)
    have h₄ := parabolic_col hh 2 (by decide)
    have h₅ := parabolic_below hg
    have h₆ := parabolic_below hh
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h₁, h₂, h₃, h₄, h₅, h₆]

theorem root_entries (hn : n < 2) {u : bigU σ n} (hu : u ∈ unip σ n) :
    u ∈ parabolic σ n ∧ ∀ i, u.val.val i i = 1 := by
  induction hu using Subgroup.closure_induction with
  | mem g h => exact ⟨h.1, h.2.1⟩
  | one => exact ⟨(parabolic σ n).one_mem, fun _ => Matrix.one_apply_eq _⟩
  | mul g h _ _ hg hh =>
    exact ⟨(parabolic σ n).mul_mem hg.1 hh.1, fun i => by
      rw [parabolic_mul_diag hn hg.1 hh.1, hg.2, hh.2, mul_one]⟩
  | inv g _ hg =>
    have hi := (parabolic σ n).inv_mem hg.1
    refine ⟨hi, fun i => ?_⟩
    have he := parabolic_mul_diag hn hi hg.1 i
    rw [hg.2, mul_one, inv_mul_cancel] at he
    exact he.symm.trans (Matrix.one_apply_eq _)

theorem root_two (u : unip σ 0) :
    ∃ z : K, σ z + z = 0 ∧ u.val.val.val = !![1,z;0,1] := by
  obtain ⟨hu, hd⟩ := root_entries (by decide) u.property
  have h₁ := parabolic_col hu 1 (by decide)
  refine ⟨u.val.val.val 0 1, ?_, ?_⟩
  · have he := congrArg (fun A => A 1 1) (preserves σ (form 0 K) u.val.property)
    simp [form, Matrix.mul_apply, Fin.sum_univ_two, hd] at he
    linear_combination he
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h₁, hd]

theorem root_three (u : unip σ 1) :
    ∃ x z : K, σ z + σ x * x + z = 0 ∧ u.val.val.val = up3 σ x z := by
  obtain ⟨hu, hd⟩ := root_entries (by decide) u.property
  have h₁ := parabolic_col hu 1 (by decide)
  have h₂ := parabolic_col hu 2 (by decide)
  have h₃ := parabolic_below hu
  have he (j) := congrArg (fun A => A 2 j) (preserves σ (form 1 K) u.val.property)
  have h₄ := he 1
  have h₅ := he 2
  simp [form, Matrix.mul_apply, Fin.sum_univ_three, hd, h₃] at h₄ h₅
  have hx : u.val.val.val 0 1 = -σ (u.val.val.val 1 2) := by linear_combination h₄
  refine ⟨u.val.val.val 1 2, u.val.val.val 0 2, ?_, ?_⟩
  · linear_combination h₅
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [up3, hd, h₁, h₂, h₃, hx]

end Shape

section Bruhat

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {r : K}

/-- Eliminate the opposite-root factor on the right. The remaining
upper triangular factor has its complete diagonal specified. -/
theorem bruhat_two {w : bigU σ 0} (hw : Weyl w) {u : unip σ 0} {z : K}
    (hu : u.val.val.val = !![1,z;0,1]) (he : σ z + z = 0) (hz : z ≠ 0)
    (hr : r ∈ ints k K) (hi : Deep k r z⁻¹) :
    ∃ l ∈ congruence σ 0 r, w * u.val * l ∈ parabolic σ 0 ∧
      (w * u.val * l).val.val 0 0 = (σ z)⁻¹ := by
  have hs : σ z = -z := eq_neg_of_add_eq_zero_left he
  obtain ⟨l, hl, hm⟩ := lower_two σ z⁻¹ (hi.mem hr) (by simp [hs])
  refine ⟨l, ⟨hl, ?_⟩, Subgroup.subset_closure ?_, ?_⟩
  · intro i j
    rw [hm]
    fin_cases i <;> fin_cases j <;> simp [Deep.zero, hi.neg]
  · intro i hii
    fin_cases i
    · exact (Nat.lt_irrefl 0 hii).elim
    · change (w.val.val * u.val.val.val * l.val.val) 1 0 = 0
      rw [hw.two, hu, hm]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hz]
  · change (w.val.val * u.val.val.val * l.val.val) 0 0 = _
    rw [hw.two, hu, hm, hs]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem bruhat_three [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {w : bigU σ 1} (hw : Weyl w) {u : unip σ 1} {x z : K}
    (hu : u.val.val.val = up3 σ x z) (he : σ z + σ x * x + z = 0) (hz : z ≠ 0)
    (hr : r ∈ ints k K) (hsr : σ r = r) (hi : Deep k r z⁻¹) (hx : Deep k r (x/σ z)) :
    ∃ l ∈ congruence σ 1 r, w * u.val * l ∈ parabolic σ 1 ∧
      (w * u.val * l).val.val 0 0 = (σ z)⁻¹ ∧
      (w * u.val * l).val.val 1 1 = -σ z / z := by
  have hsz : σ z ≠ 0 := σ.map_ne_zero_iff.mpr hz
  have hss := aut_involutive hdeg σ z
  have hiso : σ z⁻¹ + σ (x / σ z) * (x / σ z) + z⁻¹ = 0 := by
    rw [map_inv₀, map_div₀, hss]
    field_simp
    linear_combination he
  obtain ⟨l, hl, hm⟩ := lower_three hdeg σ hσ _ _ (hi.mem hr) hiso
  refine ⟨l, ⟨hl, ?_⟩, Subgroup.subset_closure ?_, ?_, ?_⟩
  · intro i j
    rw [hm]
    have hz' : Deep k r (σ z)⁻¹ := by rw [← map_inv₀]; exact hi.conj σ hsr
    have hx' : Deep k r (σ x/z) := by
      have h := hx.conj σ hsr
      rwa [map_div₀, hss] at h
    fin_cases i <;> fin_cases j <;> simp [Deep.zero, hx.neg, hz', hx', hss]
  · intro i hii
    change (w.val.val * u.val.val.val * l.val.val) i 0 = 0
    rw [hw.three, hu, up3, hm]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hii).elim
    · simp [Matrix.mul_apply, Fin.sum_univ_three, div_eq_mul_inv]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
      field_simp
      linear_combination he
  · change (w.val.val * u.val.val.val * l.val.val) 0 0 = _
    rw [hw.three, hu, up3, hm]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · change (w.val.val * u.val.val.val * l.val.val) 1 1 = _
    rw [hw.three, hu, up3, hm]
    simp [Matrix.mul_apply, Fin.sum_univ_three, hss]
    field_simp
    linear_combination he

end Bruhat

section Scale

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]

noncomputable def squareT (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] : Kˣ :=
  Units.mk0 (tpow k K 2) (tpow_ne k K 2)

theorem absK_pos (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (a : Kˣ) : 0 < absK k a := by
  unfold absK
  positivity

theorem absK_mul (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (a b : Kˣ) : absK k (a*b) = absK k a * absK k b := by
  have ha : (Algebra.norm (LaurentSeries k) (a : K)).orderTop ≠ ⊤ :=
    HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  have hb : (Algebra.norm (LaurentSeries k) (b : K)).orderTop ≠ ⊤ :=
    HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr b.ne_zero)
  have hq : (Fintype.card k : ℝ) ≠ 0 := by positivity
  unfold absK
  have hj : (Algebra.norm (LaurentSeries k) ((a*b : Kˣ) : K)).orderTop =
      ((Algebra.norm (LaurentSeries k) (a : K)).orderTop.untop ha : ℤ) +
      (↑((Algebra.norm (LaurentSeries k) (b : K)).orderTop.untop hb) : WithTop ℤ) := by
    rw [Units.val_mul, map_mul, HahnSeries.orderTop_mul, WithTop.coe_untop, WithTop.coe_untop]
  have hu : ∀ (x : WithTop ℤ) (h : x ≠ ⊤) (i j : ℤ), x = ↑i + ↑j → x.untop h = i+j := by
    intro x h i j he
    rw [← WithTop.coe_add] at he
    subst x
    rfl
  rw [hu _ _ _ _ hj, neg_add, zpow_add₀ hq]

theorem absK_square (hdeg : Module.finrank (LaurentSeries k) K = 2) :
    absK k (squareT k K) = (Fintype.card k : ℝ)^(-(4 : ℤ)) := by
  have h : (Algebra.norm (LaurentSeries k) (squareT k K : K)).orderTop = ↑(4 : ℤ) := by
    change (Algebra.norm (LaurentSeries k) (algebraMap (LaurentSeries k) K
      (HahnSeries.single ((2 : ℕ) : ℤ) (1 : k)))).orderTop = _
    rw [Algebra.norm_algebraMap, hdeg, HahnSeries.single_pow, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have he : ∀ (x : WithTop ℤ) (hx : x ≠ ⊤), x = ↑(4 : ℤ) → x.untop hx = 4 := by
    intro x hx h'
    subst x
    rfl
  unfold absK
  rw [he _ _ h]

theorem modulus_square (hdeg : Module.finrank (LaurentSeries k) K = 2) (n : ℕ) (s : ℂ) :
    (absK k (squareT k K) : ℂ) ^ (s + ((↑(n+1 : ℕ) : ℂ)/2)) =
    parameter (Fintype.card k) s ^ 4 / ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ) := by
  have hq := Fintype.one_lt_card (α := k)
  have hm : (absK k (squareT k K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absK_pos k _).ne'
  rw [Complex.cpow_add _ _ hm, absK_square hdeg, parameter_zpow hq 4 s,
    parameter_zpow hq 4, zpow_ofNat, zpow_ofNat]
  rw [show parameter (Fintype.card k) ((↑(n+1 : ℕ) : ℂ)/2) =
    (Fintype.card k : ℂ) ^ (-((↑(n+1 : ℕ) : ℂ)/2)) from rfl, ← Complex.cpow_ofNat_mul, show (4 : ℂ) * -(↑(n+1 : ℕ) / 2) =
    -((↑(2*(n+1) : ℕ)) : ℂ) by push_cast; ring, Complex.cpow_neg, Complex.cpow_natCast,
    Nat.cast_pow, div_eq_mul_inv]

noncomputable def inducing (ψ : Kˣ →* ℂˣ) (k : Type) [Field k] [Fintype k]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (n : ℕ) (s : ℂ) (a : Kˣ) :=
  (ψ a : ℂ) * ((absK k a : ℂ) ^ (s + ((↑(n+1 : ℕ) : ℂ)/2)))

theorem inducing_scale (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (ψ : Kˣ →* ℂˣ) (n : ℕ) (s : ℂ) (a : Kˣ) :
    inducing ψ k n s (squareT k K * a) =
      ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
        ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) * inducing ψ k n s a := by
  unfold inducing
  rw [map_mul, Units.val_mul, absK_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
    (absK_pos k _).le (absK_pos k _).le, modulus_square hdeg]
  ring

end Scale

section Compare

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

theorem Flat.compare_parabolic (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hn : n < 2)
    {p p' : bigU σ n} (hp : p ∈ parabolic σ n) (hp' : p' ∈ parabolic σ n)
    (ha : p.val.val 0 0 = tpow k K 2 * p'.val.val 0 0)
    (hh : ∀ i j : Fin n, p.val.val (mid n i) (mid n j) = p'.val.val (mid n i) (mid n j))
    (s : ℂ) (v : bigU σ n) :
    f s (p*v) = ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
      ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) • f s (p'*v) := by
  obtain ⟨m, a, h, he, hd, u, hu, heq⟩ := split_parabolic hdeg hn hp
  obtain ⟨m', a', h', he', hd', u', hu', heq'⟩ := split_parabolic hdeg hn hp'
  have haa : a = squareT k K * a' := by
    apply Units.ext
    change (a : K) = tpow k K 2 * (a' : K)
    rw [← he.1, ← he'.1, hd, hd', ha]
  have hhh : h = h' := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    have hij : j = i := by omega
    subst j
    rw [← he.2.2.1, ← he'.2.2.1, hd, hd', hh]
  rw [heq, heq', hf.2.1 _ _ _ _ he _ hu, hf.2.1 _ _ _ _ he' _ hu', haa, hhh]
  change inducing ψ k n s (squareT k K * a') • _ = _ • inducing ψ k n s a' • _
  rw [inducing_scale hdeg, mul_smul]

omit [Algebra.IsSeparable (LaurentSeries k) K] [Fintype k]
  [Module.Finite (LaurentSeries k) K] [AddCommGroup V] [Module ℂ V] in
theorem Flat.remove_error {r : K} (hL : ∀ s g, ∀ l ∈ congruence σ n r, f s (g*l) = f s g)
    {v l : bigU σ n} (hv : v ∈ bigK σ n) (hl : l ∈ congruence σ n r) (s : ℂ) (g : bigU σ n) :
    f s (g*l*v) = f s (g*v) := by
  have hi := (bigK σ n).inv_mem hv
  have h : v⁻¹*l*v ∈ congruence σ n r := by
    refine ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hi hl.1) hv, ?_⟩
    simpa only [inv_inv] using hl.2.conjugate hi
  rw [show g*l*v = g*v*(v⁻¹*l*v) by group, hL _ _ _ h]

theorem tail_step_at_two {τ : smallGroup σ 0 →* (V ≃ₗ[ℂ] V)}
    {f : ℂ → bigU σ 0 → V} (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    {w v : bigU σ 0} (hw : Weyl w)
    {r : K} (hr : r ∈ ints k K)
    (hL : ∀ s g, ∀ l ∈ congruence σ 0 r, f s (g*l*v) = f s (g*v))
    {u u' : unip σ 0} {z z' : K}
    (hu : u.val.val.val = !![1,z;0,1]) (he : σ z + z = 0) (hz : z ≠ 0)
    (hu' : u'.val.val.val = !![1,z';0,1]) (he' : σ z' + z' = 0)
    (hz' : z' = tpow k K 2 * z) (hi : Deep k r z⁻¹) (hi' : Deep k r z'⁻¹) (s : ℂ) :
    f s (w*u.val*v) = ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
      ((Fintype.card k ^ (2*(0+1)) : ℕ) : ℂ)) • f s (w*u'.val*v) := by
  have ht := tpow_ne k K 2
  have hs : σ (tpow k K 2) = tpow k K 2 := σ.commutes _
  obtain ⟨l, hl, hp, ha⟩ := bruhat_two hw hu he hz hr hi
  obtain ⟨l', hl', hp', ha'⟩ := bruhat_two hw hu' he' (hz'.trans_ne (mul_ne_zero ht hz)) hr hi'
  rw [← hL s (w*u.val) l hl, ← hL s (w*u'.val) l' hl']
  refine hf.compare_parabolic hdeg (by decide) hp hp' ?_ (fun i => Fin.elim0 i) s v
  rw [ha, ha', hz', map_mul, hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

theorem tail_step_at_three {τ : smallGroup σ 1 →* (V ≃ₗ[ℂ] V)}
    {f : ℂ → bigU σ 1 → V} (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    {w v : bigU σ 1} (hw : Weyl w)
    {r : K} (hr : r ∈ ints k K) (hsr : σ r = r)
    (hL : ∀ s g, ∀ l ∈ congruence σ 1 r, f s (g*l*v) = f s (g*v))
    {u u' : unip σ 1} {x z x' z' : K}
    (hu : u.val.val.val = up3 σ x z) (he : σ z + σ x * x + z = 0) (hz : z ≠ 0)
    (hu' : u'.val.val.val = up3 σ x' z') (he' : σ z' + σ x' * x' + z' = 0)
    (hz' : z' = tpow k K 2 * z) (hi : Deep k r z⁻¹) (hi' : Deep k r z'⁻¹)
    (hx : Deep k r (x/σ z)) (hx' : Deep k r (x'/σ z')) (s : ℂ) :
    f s (w*u.val*v) = ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
      ((Fintype.card k ^ (2*(1+1)) : ℕ) : ℂ)) • f s (w*u'.val*v) := by
  have ht := tpow_ne k K 2
  have hs : σ (tpow k K 2) = tpow k K 2 := σ.commutes _
  obtain ⟨l, hl, hp, ha, hb⟩ := bruhat_three hdeg hσ hw hu he hz hr hsr hi hx
  obtain ⟨l', hl', hp', ha', hb'⟩ := bruhat_three hdeg hσ hw hu' he'
    (hz'.trans_ne (mul_ne_zero ht hz)) hr hsr hi' hx'
  rw [← hL s (w*u.val) l hl, ← hL s (w*u'.val) l' hl']
  refine hf.compare_parabolic hdeg (by decide) hp hp' ?_ ?_ s v
  · rw [ha, ha', hz', map_mul, hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  · intro i j
    fin_cases i; fin_cases j
    change (w*u.val*l).val.val 1 1 = (w*u'.val*l').val.val 1 1
    rw [hb, hb', hz', map_mul, hs]
    field_simp

end Compare

section Dilation

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

def Dilates (e : unip σ n ≃* unip σ n) : Prop :=
  ∀ (u : unip σ n) (i j : Fin (n+2)), (e u).val.val.val i j =
    torus n (tpow k K 1)⁻¹ i * u.val.val.val i j * (torus n (tpow k K 1)⁻¹ j)⁻¹

theorem dilation_data (σ : K ≃ₐ[LaurentSeries k] K) (hn : n < 2) :
    ∃ (m : bigU σ n) (e : unip σ n ≃* unip σ n),
      m.val.val = diagonal (torus n (tpow k K 1)⁻¹) ∧
      (∀ u, (e u).val = m*u.val*m⁻¹) ∧ Dilates e := by
  let b := (tpow k K 1)⁻¹
  have hb : b ≠ 0 := inv_ne_zero (tpow_ne k K 1)
  have hs : σ b = b := by unfold b; rw [map_inv₀, show σ (tpow k K 1) = tpow k K 1 from σ.commutes _]
  let d := torus n b
  have hne (i) : d i ≠ 0 := by unfold d torus; split_ifs <;> simp [hb]
  let M : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨diagonal d, diagonal (fun i => (d i)⁻¹), by
      rw [diagonal_mul_diagonal]; simp [hne, diagonal_one], by
      rw [diagonal_mul_diagonal]; simp [hne, diagonal_one]⟩
  have hM : M ∈ bigU σ n := by
    apply Subgroup.subset_closure
    change ((diagonal d).map σ).transpose * form n K * diagonal d = form n K
    rw [diagonal_map (map_zero σ), diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul, form, Matrix.of_apply]
    by_cases hij : i.val + j.val = n+1
    · simp only [hij, ↓reduceIte, mul_one]
      unfold d torus
      split_ifs <;> first | omega | simp [hs, hb]
    · simp [hij]
  let m : bigU σ n := ⟨M, hM⟩
  have hm : m.val.val = diagonal d := rfl
  let E : unip σ n ≃* unip σ n := {
    toFun := fun u => ⟨m*u.val*m⁻¹, conjugate_root hn hm u.property⟩
    invFun := fun u => ⟨m⁻¹*u.val*(m⁻¹)⁻¹, conjugate_root hn (diagonal_inverse hm) u.property⟩
    left_inv := by intro x; apply Subtype.ext; dsimp only; group
    right_inv := by intro x; apply Subtype.ext; dsimp only; group
    map_mul' := by intro x y; apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
  refine ⟨m, E, hm, fun _ => rfl, fun u i j => ?_⟩
  change (m.val.val * u.val.val.val * (m⁻¹).val.val) i j = _
  rw [hm, diagonal_inverse hm, mul_diagonal, diagonal_mul]

theorem dilation (σ : K ≃ₐ[LaurentSeries k] K) (hn : n < 2) :
    ∃ e : unip σ n ≃* unip σ n, Dilates e := by
  obtain ⟨_, e, _, _, he⟩ := dilation_data σ hn
  exact ⟨e, he⟩

theorem tpow_zero (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :
    tpow k K 0 = 1 := by simp [tpow, ← HahnSeries.C_apply]

theorem Dilates.two {e : unip σ 0 ≃* unip σ 0} (he : Dilates e)
    {u : unip σ 0} {z : K} (hu : u.val.val.val = !![1,z;0,1]) :
    (e u).val.val.val = !![1,tpow k K 2*z;0,1] := by
  have h := tpow_ne k K 1
  ext i j
  rw [he, hu, show tpow k K 2 = _ from tpow_add k K 1 1]
  fin_cases i <;> fin_cases j <;> simp [torus, h]
  ring

theorem Dilates.three {e : unip σ 1 ≃* unip σ 1} (he : Dilates e)
    {u : unip σ 1} {x z : K} (hu : u.val.val.val = up3 σ x z) :
    (e u).val.val.val = up3 σ (tpow k K 1*x) (tpow k K 2*z) := by
  have h := tpow_ne k K 1
  have hs : σ (tpow k K 1) = tpow k K 1 := σ.commutes _
  ext i j
  rw [he, hu, show tpow k K 2 = _ from tpow_add k K 1 1]
  fin_cases i <;> fin_cases j <;> simp [up3, torus, h, hs] <;> ring

theorem Dilates.iter_two {e : unip σ 0 ≃* unip σ 0} (he : Dilates e)
    {u : unip σ 0} {z : K} (hu : u.val.val.val = !![1,z;0,1]) (m : ℕ) :
    (e^[m] u).val.val.val = !![1,tpow k K (2*m)*z;0,1] := by
  induction m with
  | zero => simpa [tpow_zero] using hu
  | succ m ih =>
    rw [Function.iterate_succ_apply', he.two ih, show 2*(m+1) = 2 + 2*m by omega,
      tpow_add, mul_assoc]

theorem Dilates.iter_three {e : unip σ 1 ≃* unip σ 1} (he : Dilates e)
    {u : unip σ 1} {x z : K} (hu : u.val.val.val = up3 σ x z) (m : ℕ) :
    (e^[m] u).val.val.val = up3 σ (tpow k K m*x) (tpow k K (2*m)*z) := by
  induction m with
  | zero => simpa [tpow_zero] using hu
  | succ m ih =>
    rw [Function.iterate_succ_apply', he.three ih, show 2*(m+1) = 2 + 2*m by omega,
      show m+1 = 1+m by omega, tpow_add, tpow_add, mul_assoc, mul_assoc]

end Dilation

section Orbit

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

noncomputable abbrev rootLevel (σ : K ≃ₐ[LaurentSeries k] K) (n l : ℕ) : Subgroup (unip σ n) :=
  (congruence σ n (tpow k K l)).comap (unip σ n).subtype

theorem fiber_compact {v : bigU σ n} (hv : v ∈ bigK σ n) (l : ℕ) :
    fiber (unip σ n) (congruence σ n (tpow k K l)) v = rootLevel σ n l := by
  ext u
  constructor
  · rintro ⟨x, hx, he⟩
    change v*x*v⁻¹ = u.val at he
    change u.val ∈ congruence σ n (tpow k K l)
    rw [← he]
    exact ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hv hx.1) ((bigK σ n).inv_mem hv),
      hx.2.conjugate hv⟩
  · intro h
    change u.val ∈ congruence σ n (tpow k K l) at h
    have hi := (bigK σ n).inv_mem hv
    refine ⟨v⁻¹*u.val*v, ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hi h.1) hv, ?_⟩, ?_⟩
    · simpa only [inv_inv] using h.2.conjugate hi
    · change v * (v⁻¹*u.val*v) * v⁻¹ = u.val; group

theorem rootLevel_two {u : unip σ 0} {z : K} (hu : u.val.val.val = !![1,z;0,1])
    (he : σ z + z = 0) (l : ℕ) :
    u ∈ rootLevel σ 0 l ↔ Deep k (tpow k K l) z := by
  change u.val ∈ congruence σ 0 (tpow k K l) ↔ _
  constructor
  · intro h
    have h' := h.2.off (by decide : (0 : Fin 2) ≠ 1)
    rw [hu] at h'; exact h'
  intro hz
  obtain ⟨v, hv, hv'⟩ := lower_two σ (-z) ((ints k K).neg_mem (hz.mem (tpow_mem _ _ _)))
    (by rw [map_neg, ← neg_add, he, neg_zero])
  obtain ⟨w, hw, hw'⟩ := swap_two σ
  have heq : u.val = w*v*w := by
    apply Subtype.ext
    apply Units.ext
    change u.val.val.val = w.val.val * v.val.val * w.val.val
    rw [hu, hv', hw', neg_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨heq.symm ▸ (bigK σ 0).mul_mem ((bigK σ 0).mul_mem hw hv) hw, ?_⟩
  intro i j
  rw [hu]
  fin_cases i <;> fin_cases j <;> simp [Deep.zero, hz]

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem rootLevel_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {u : unip σ 1} {x z : K} (hu : u.val.val.val = up3 σ x z)
    (he : σ z + σ x * x + z = 0) (l : ℕ) :
    u ∈ rootLevel σ 1 l ↔ Deep k (tpow k K l) x ∧ Deep k (tpow k K l) z := by
  change u.val ∈ congruence σ 1 (tpow k K l) ↔ _
  constructor
  · intro h
    have h₁ := h.2.off (by decide : (1 : Fin 3) ≠ 2)
    have h₂ := h.2.off (by decide : (0 : Fin 3) ≠ 2)
    rw [hu] at h₁ h₂; exact ⟨h₁, h₂⟩
  rintro ⟨hx, hz⟩
  have hs := aut_involutive hdeg σ z
  obtain ⟨v, hv, hv'⟩ := lower_three hdeg σ hσ (-x) (σ z)
    (conjugate_integral σ (hz.mem (tpow_mem _ _ _)))
    (by rw [hs, map_neg, neg_mul_neg]; linear_combination he)
  obtain ⟨w, hw, hw'⟩ := swap_three σ
  have heq : u.val = w*v*w := by
    apply Subtype.ext
    apply Units.ext
    change u.val.val.val = w.val.val * v.val.val * w.val.val
    rw [hu, hv', hw', neg_neg, hs, map_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up3, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨heq.symm ▸ (bigK σ 1).mul_mem ((bigK σ 1).mul_mem hw hv) hw, ?_⟩
  have hsc : σ (tpow k K l) = tpow k K l := σ.commutes _
  intro i j
  rw [hu]
  fin_cases i <;> fin_cases j <;> simp [up3, Deep.zero, hx, hz, (hx.conj σ hsc).neg]

theorem Dilates.into_level (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {e : unip σ n ≃* unip σ n}
    (he : Dilates e) (l : ℕ) :
    (rootLevel σ n l).map e.toMonoidHom ≤ rootLevel σ n l := by
  rintro _ ⟨u, hu, rfl⟩
  change e u ∈ rootLevel σ n l
  interval_cases n
  · obtain ⟨z, hz, hm⟩ := root_two u
    obtain ⟨z', hz', hm'⟩ := root_two (e u)
    have h : z' = tpow k K 2 * z :=
      congrArg (fun A => A 0 1) (hm'.symm.trans (he.two hm))
    subst z'
    exact (rootLevel_two hm' hz' l).mpr (((rootLevel_two hm hz l).mp hu).mul' (tpow_mem _ _ _))
  · obtain ⟨x, z, hz, hm⟩ := root_three u
    obtain ⟨x', z', hz', hm'⟩ := root_three (e u)
    have h := hm'.symm.trans (he.three hm)
    have hx' : x' = tpow k K 1 * x := congrArg (fun A => A 1 2) h
    have hzz : z' = tpow k K 2 * z := congrArg (fun A => A 0 2) h
    subst x' z'
    obtain ⟨hx, hdz⟩ := (rootLevel_three hdeg hσ hm hz l).mp hu
    exact (rootLevel_three hdeg hσ hm' hz' l).mpr
      ⟨hx.mul' (tpow_mem _ _ _), hdz.mul' (tpow_mem _ _ _)⟩

variable [Fintype k]

theorem eventually_deep (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (x : K) (l : ℕ) :
    ∃ m : ℕ, ∀ i ≥ m, Deep k (tpow k K l) (tpow k K i * x) := by
  have h : ∃ j, tpow k K j * x ∈ ints k K := by
    by_cases hx : x ∈ ints k K
    · exact ⟨0, (ints k K).mul_mem (tpow_mem _ _ _) hx⟩
    have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Subring.zero_mem _)
    obtain ⟨j, _, v, hv, he⟩ := depth_power
      ((integral_or_inv hdeg σ hσ x).resolve_left hx) (inv_ne_zero hx0)
    refine ⟨j, ?_⟩
    rw [he, mul_comm _ v, mul_assoc, inv_mul_cancel₀ hx0, mul_one]; exact hv
  obtain ⟨j, hj⟩ := h
  refine ⟨l+j, fun i hi => ?_⟩
  obtain ⟨b, hb, he⟩ := tpow_dvd (k := k) (K := K) hi
  rw [he, tpow_add]
  exact ⟨b * (tpow k K j * x), (ints k K).mul_mem hb hj, by ring⟩

theorem Dilates.reaches_level (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {e : unip σ n ≃* unip σ n}
    (he : Dilates e) (l : ℕ) (u : unip σ n) : ∃ j : ℕ, e^[j] u ∈ rootLevel σ n l := by
  interval_cases n
  · obtain ⟨z, _, hm⟩ := root_two u
    obtain ⟨j, hj⟩ := eventually_deep hdeg hσ z l
    obtain ⟨z', hz', hm'⟩ := root_two (e^[j] u)
    have h : z' = tpow k K (2*j) * z :=
      congrArg (fun A => A 0 1) (hm'.symm.trans (he.iter_two hm j))
    subst z'
    exact ⟨j, (rootLevel_two hm' hz' l).mpr (hj _ (by omega))⟩
  · obtain ⟨x, z, _, hm⟩ := root_three u
    obtain ⟨i, hi⟩ := eventually_deep hdeg hσ x l
    obtain ⟨j, hj⟩ := eventually_deep hdeg hσ z l
    let m := i+j
    obtain ⟨x', z', hz', hm'⟩ := root_three (e^[m] u)
    have h := hm'.symm.trans (he.iter_three hm m)
    have hx' : x' = tpow k K m * x := congrArg (fun A => A 1 2) h
    have hzz : z' = tpow k K (2*m) * z := congrArg (fun A => A 0 2) h
    subst x' z'
    exact ⟨m, (rootLevel_three hdeg hσ hm' hz' l).mpr
      ⟨hi _ (by unfold m; omega), hj _ (by unfold m; omega)⟩⟩

end Orbit

section FiniteTail

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem contraction_exceptions (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d) (m : ℕ) :
    ∃ t : Finset (G ⧸ D), ∀ x : G, e^[m] x ∈ D → (x : G ⧸ D) ∈ t := by
  classical
  obtain ⟨E, hE⟩ := quotient_contraction D e he hi hd
  induction m with
  | zero =>
    refine ⟨{((1:G) : G ⧸ D)}, fun x hx => ?_⟩
    rw [Finset.mem_singleton, QuotientGroup.eq, mul_one]
    exact D.inv_mem hx
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(t ×ˢ (Finset.univ : Finset (Fin d))).image E.symm, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply] at hx
    exact Finset.mem_image.mpr ⟨E x, Finset.mem_product.mpr
      ⟨by rw [hE]; exact ht _ hx, Finset.mem_univ _⟩, E.symm_apply_apply _⟩

theorem tail_of_eventual (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d)
    (hc : ∀ x, ∃ j : ℕ, e^[j] x ∈ D) {q : ℕ} {a : ℂ} (F : ℂ → G ⧸ D → V)
    (m : ℕ) (ht : ∀ (s : ℂ) (x : G), e^[m] x ∉ D →
      F s x = (a * parameter q s ^ 4 / d) • F s (e x)) : TailLaw q a F := by
  obtain ⟨t, h⟩ := contraction_exceptions D e he hi hd m
  exact tail_of_contraction D e he hi hd hc F t fun s x hx => ht s x (mt (h x) hx)

end FiniteTail

section Outer

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K}

theorem coordinate_integral (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {x z : K} (he : σ z + σ x * x + z = 0)
    (hz : z ∈ ints k K) : x ∈ ints k K := by
  apply integral_of_prod hdeg σ hσ
  rw [show σ x * x = -(σ z + z) by linear_combination he]
  exact (ints k K).neg_mem ((ints k K).add_mem (conjugate_integral σ hz) hz)

theorem outside_inverse (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {z : K} {l : ℕ}
    (hz : tpow k K (2*l) * z ∉ ints k K) :
    z ≠ 0 ∧ Deep k (tpow k K (2*l)) z⁻¹ := by
  have hn : z ≠ 0 := fun h => hz (by rw [h, mul_zero]; exact Subring.zero_mem _)
  have ht := tpow_ne k K (2*l)
  refine ⟨hn, _, (integral_or_inv hdeg σ hσ _).resolve_left hz, ?_⟩
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

theorem outside_two (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {e : unip σ 0 ≃* unip σ 0} (he : Dilates e)
    {u : unip σ 0} {z : K} (hu : u.val.val.val = !![1,z;0,1]) {l : ℕ}
    (hout : e^[2*l] u ∉ rootLevel σ 0 l) :
    z ≠ 0 ∧ Deep k (tpow k K l) z⁻¹ := by
  have hz : tpow k K (2*l) * z ∉ ints k K := by
    intro hz
    obtain ⟨z', he', hu'⟩ := root_two (e^[2*l] u)
    have h : z' = tpow k K (2*(2*l)) * z :=
      congrArg (fun A => A 0 1) (hu'.symm.trans (he.iter_two hu (2*l)))
    apply hout
    apply (rootLevel_two hu' he' l).mpr
    rw [h, show 2*(2*l) = 2*l + 2*l by omega, tpow_add, mul_assoc]
    exact (tpow_dvd (by omega)).mul hz
  obtain ⟨hn, hd⟩ := outside_inverse hdeg hσ hz
  exact ⟨hn, (tpow_dvd (by omega)).trans hd⟩

theorem outside_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {e : unip σ 1 ≃* unip σ 1} (he : Dilates e)
    {u : unip σ 1} {x z : K} (hu : u.val.val.val = up3 σ x z)
    (hiso : σ z + σ x * x + z = 0) {l : ℕ}
    (hout : e^[2*l] u ∉ rootLevel σ 1 l) :
    z ≠ 0 ∧ Deep k (tpow k K l) z⁻¹ ∧ Deep k (tpow k K l) (x / σ z) := by
  have hs : σ (tpow k K l) = tpow k K l := σ.commutes _
  have ht : tpow k K (2*l) = tpow k K l * tpow k K l := by rw [two_mul, tpow_add]
  have hz : tpow k K (2*l) * z ∉ ints k K := by
    intro hz
    have h₁ : tpow k K l * x ∈ ints k K := by
      refine coordinate_integral hdeg hσ ?_ hz
      rw [ht, map_mul, map_mul, map_mul, hs]
      linear_combination (tpow k K l)^2 * hiso
    obtain ⟨x', z', he', hu'⟩ := root_three (e^[2*l] u)
    have h := hu'.symm.trans (he.iter_three hu (2*l))
    have h₁' : x' = tpow k K (2*l) * x := congrArg (fun A => A 1 2) h
    have h₂' : z' = tpow k K (2*(2*l)) * z := congrArg (fun A => A 0 2) h
    apply hout
    apply (rootLevel_three hdeg hσ hu' he' l).mpr
    constructor
    · rw [h₁', ht, mul_assoc]; exact (Deep.self _).mul h₁
    · rw [h₂', show 2*(2*l) = 2*l + 2*l by omega, tpow_add, mul_assoc]
      exact (tpow_dvd (by omega)).mul hz
  obtain ⟨hn, hd⟩ := outside_inverse hdeg hσ hz
  have hs0 : σ z ≠ 0 := σ.map_ne_zero_iff.mpr hn
  have ht0 := tpow_ne k K l
  refine ⟨hn, (tpow_dvd (by omega)).trans hd, x / σ z / tpow k K l, ?_,
    (mul_div_cancel₀ _ ht0).symm⟩
  refine coordinate_integral hdeg hσ ?_ ((integral_or_inv hdeg σ hσ _).resolve_left hz)
  rw [ht, map_inv₀, map_mul, map_mul, hs, map_div₀, map_div₀, hs, aut_involutive hdeg σ z]
  field_simp
  linear_combination hiso

end Outer

section LocalTail

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

def DilationIndex (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ e : unip σ n ≃* unip σ n, Dilates e →
    ((rootLevel σ n l).map e.toMonoidHom).relIndex (rootLevel σ n l) =
      Fintype.card k ^ (2*(n+1))

theorem Flat.outside_step_at (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w v : bigU σ n} (hw : Weyl w)
    {l : ℕ} (hL : ∀ s g, ∀ u ∈ congruence σ n (tpow k K l), f s (g*u*v) = f s (g*v))
    {e : unip σ n ≃* unip σ n} (he : Dilates e)
    (s : ℂ) (u : unip σ n) (hout : e^[2*l+1] u ∉ rootLevel σ n l) :
    f s (w*u.val*v) = ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
      ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) • f s (w*(e u).val*v) := by
  have h₁ : e^[2*l] u ∉ rootLevel σ n l := by
    intro h
    apply hout
    rw [Function.iterate_succ_apply']
    exact he.into_level hdeg hσ hn l (Subgroup.mem_map_of_mem _ h)
  have h₂ : e^[2*l] (e u) ∉ rootLevel σ n l := by
    rwa [Function.iterate_succ_apply] at hout
  interval_cases n
  · obtain ⟨z, hz, hu⟩ := root_two u
    obtain ⟨z', hz', hu'⟩ := root_two (e u)
    obtain ⟨hz0, hi⟩ := outside_two hdeg hσ he hu h₁
    have hi' := (outside_two hdeg hσ he hu' h₂).2
    have h : z' = tpow k K 2 * z :=
      congrArg (fun A => A 0 1) (hu'.symm.trans (he.two hu))
    exact tail_step_at_two hf hdeg hw (tpow_mem k K l) hL hu hz hz0 hu' hz' h hi hi' s
  · obtain ⟨x, z, hz, hu⟩ := root_three u
    obtain ⟨x', z', hz', hu'⟩ := root_three (e u)
    obtain ⟨hz0, hi, hx⟩ := outside_three hdeg hσ he hu hz h₁
    obtain ⟨_, hi', hx'⟩ := outside_three hdeg hσ he hu' hz' h₂
    have h : z' = tpow k K 2 * z :=
      congrArg (fun A => A 0 2) (hu'.symm.trans (he.three hu))
    exact tail_step_at_three hf hdeg hσ hw (tpow_mem k K l) (σ.commutes _) hL hu hz hz0
      hu' hz' h hi hi' hx hx' s

theorem Flat.compact_tail (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w v : bigU σ n} (hw : Weyl w) (hv : v ∈ bigK σ n)
    (hi : DilationIndex σ n) {l : ℕ} (hl : 1 ≤ l)
    (hL : ∀ s g, ∀ u ∈ congruence σ n (tpow k K l), f s (g*u) = f s g) :
    TailLaw (Fintype.card k) (ψ (squareT k K) : ℂ)
      (fun s (i : unip σ n ⧸ fiber (unip σ n) (congruence σ n (tpow k K l)) v) =>
        f s (w * (Quotient.out i).val * v)) := by
  let L := congruence σ n (tpow k K l)
  let D := fiber (unip σ n) L v
  have hD : D = rootLevel σ n l := fiber_compact hv l
  obtain ⟨e, he⟩ := dilation σ hn
  have hsub : D.map e.toMonoidHom ≤ D := hD.symm ▸ he.into_level hdeg hσ hn l
  have hidx : (D.map e.toMonoidHom).relIndex D = Fintype.card k ^ (2*(n+1)) := by
    rw [hD]; exact hi l hl e he
  have hc : ∀ x, ∃ j : ℕ, e^[j] x ∈ D := by
    rw [hD]; exact he.reaches_level hdeg hσ hn l
  have hout (s : ℂ) (x : unip σ n) :
      f s (w * (Quotient.out (x : unip σ n ⧸ D)).val * v) = f s (w * x.val * v) :=
    fiber_congr (unip σ n) L (f s) (hL s) w v _ x (QuotientGroup.out_eq' _)
  refine tail_of_eventual D e hsub hidx (by positivity) hc _ (2*l+1) ?_
  intro s x hx
  rw [hout, hout]
  rw [hD] at hx
  exact hf.outside_step_at hdeg hσ hn hw
    (fun s g _ hl => Flat.remove_error hL hv hl s g) he s x hx

theorem intertwines_of_index (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w : bigU σ n} (hw : Weyl w)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hs : SmoothAt k ψ c)
    {Q : Polynomial ℂ} (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hsimple : ∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1)
    (hi : DilationIndex σ n) : ∃ M, Intertwines τ w ψ Q M := by
  refine intertwines_of_compact_tail ho hdeg hσ hn hw hscalar hc hc0 hsc hs ha hd hsimple ?_
  exact fun _ hf _ hl hL _ hv => hf.compact_tail hdeg hσ hn hw hv hi hl hL

end LocalTail

section Digits

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable def psMap (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :
    PowerSeries k →+* K :=
  (algebraMap (LaurentSeries k) K).comp (HahnSeries.ofPowerSeries ℤ k)

noncomputable def digit (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] : k →+* K :=
  (psMap k K).comp PowerSeries.C

theorem ps_injective : Function.Injective (psMap k K) :=
  (algebraMap (LaurentSeries k) K).injective.comp HahnSeries.ofPowerSeries_injective

theorem ps_int (x : PowerSeries k) : psMap k K x ∈ ints k K :=
  base_integral ((LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨x, rfl⟩)

theorem ps_X : psMap k K PowerSeries.X = tpow k K 1 := by
  simp [psMap, tpow, HahnSeries.ofPowerSeries_X]

theorem digit_int (x : k) : digit k K x ∈ ints k K := ps_int (PowerSeries.C x)

theorem fixed_series (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {x : K}
    (hs : σ x = x) (hx : x ∈ ints k K) : ∃ f, psMap k K f = x := by
  let R := LaurentSeries.powerSeries_as_subring k
  let e := LaurentSeries.powerSeriesEquivSubring k
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing R (LaurentSeries k) :=
    IsFractionRing.of_ringEquiv_left e.symm (by
      intro a
      exact congrArg (fun b : R => (b : LaurentSeries k)) (e.apply_symm_apply a).symm)
  obtain ⟨y, rfl⟩ := fixed_base hdeg σ hσ hs
  have hy : IsIntegral R y := IsIntegral.tower_bot (algebraMap (LaurentSeries k) K).injective hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  obtain ⟨f, rfl⟩ := e.surjective z
  exact ⟨f, congrArg (algebraMap (LaurentSeries k) K) hz⟩

theorem tpow_proper (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) :
    ¬ Deep k (tpow k K 1) 1 := by
  rintro ⟨y, hy, he⟩
  have ht : σ (tpow k K 1) = tpow k K 1 := σ.commutes _
  have hsy : σ y = y := by
    apply mul_left_cancel₀ (tpow_ne k K 1)
    rw [← ht, ← map_mul, ht, ← he, map_one]
  obtain ⟨f, rfl⟩ := fixed_series hdeg σ hσ hsy hy
  have hf : (1 : PowerSeries k) = PowerSeries.X * f :=
    ps_injective (K := K) (by rw [map_one, map_mul, ps_X]; exact he)
  simpa using congrArg PowerSeries.constantCoeff hf

theorem Deep.cancel {b r x : K} (hb : b ≠ 0) :
    Deep k (b*r) (b*x) ↔ Deep k r x := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, mul_left_cancel₀ hb (he.trans (mul_assoc _ _ _))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (mul_assoc _ _ _).symm⟩

theorem Deep.product {d r x y : K} (hx : Deep k d x) (hy : Deep k r y) :
    Deep k (d*r) (x*y) := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨v*w, (ints k K).mul_mem hv hw, by ring⟩

theorem primitive_trace_aux (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    (m : ℕ) {x : K} (hx : x ∈ ints k K) (hx0 : x ≠ 0)
    (hsx : σ x = -x) (hd : Deep k x (tpow k K m)) :
    ∃ b ∈ ints k K, b ≠ 0 ∧ σ b = -b ∧ ¬ Deep k (tpow k K 1) b := by
  induction m generalizing x with
  | zero =>
    refine ⟨x, hx, hx0, hsx, fun h => tpow_proper hdeg σ hσ ?_⟩
    rw [tpow_zero] at hd
    exact h.trans hd
  | succ m ih =>
    by_cases h : Deep k (tpow k K 1) x
    · obtain ⟨y, hy, rfl⟩ := h
      have hsy : σ y = -y := by
        apply mul_left_cancel₀ (tpow_ne k K 1)
        rw [map_mul, show σ (tpow k K 1) = tpow k K 1 from σ.commutes _, ← mul_neg] at hsx
        exact hsx
      rw [Nat.add_comm m 1, tpow_add] at hd
      exact ih hy (right_ne_zero_of_mul hx0) hsy ((Deep.cancel (tpow_ne k K 1)).mp hd)
    · exact ⟨x, hx, hx0, hsx, h⟩

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem primitive_trace [Fintype k] (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) :
    ∃ b ∈ ints k K, b ≠ 0 ∧ σ b = -b ∧ ¬ Deep k (tpow k K 1) b := by
  have hn : ∃ x : K, σ x ≠ x := by
    by_contra! h
    apply hσ
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hn
  have hy : ∃ y ∈ ints k K, σ y ≠ y := by
    rcases integral_or_inv hdeg σ hσ x with h | h
    · exact ⟨x, h, hx⟩
    · exact ⟨x⁻¹, h, by rw [map_inv₀, Ne, inv_inj]; exact hx⟩
  obtain ⟨y, hy, hsy⟩ := hy
  have hi := (ints k K).sub_mem (conjugate_integral σ hy) hy
  have hz := sub_ne_zero.mpr hsy
  obtain ⟨m, _, hm⟩ := depth_power hi hz
  exact primitive_trace_aux hdeg σ hσ m hi hz
    (by rw [map_sub, aut_involutive hdeg σ, neg_sub]) hm

theorem primitive_ratio (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {b x : K} (hb : ¬ Deep k (tpow k K 1) b) (hx : x ∈ ints k K)
    (hs : σ (x/b) = x/b) : x/b ∈ ints k K := by
  rcases integral_or_inv hdeg σ hσ (x/b) with h | h
  · exact h
  have hs' : σ (x/b)⁻¹ = (x/b)⁻¹ := by rw [map_inv₀, hs]
  obtain ⟨f, hf⟩ := fixed_series hdeg σ hσ hs' h
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact Subring.zero_mem _
  by_cases hunit : IsUnit f
  · obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hunit
    have hg' : psMap k K g = x/b := by
      rw [← inv_inv (x/b), ← hf]
      exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hg, map_one])).symm
    rw [← hg']; exact ps_int _
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hunit
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hunit
  exfalso
  apply hb
  refine ⟨_, (ints k K).mul_mem (ps_int g) hx, ?_⟩
  rw [← mul_assoc, ← ps_X, ← map_mul, ← hg, hf, inv_div, div_mul_cancel₀ _ hx0]

theorem digit_decompose (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {b x : K} (hb : ¬ Deep k (tpow k K 1) b) (hx : x ∈ ints k K)
    (hs : σ (x/b) = x/b) (hbi : b ∈ ints k K) :
    ∃ c : k, Deep k (tpow k K 1) (x - b * digit k K c) := by
  have hb0 : b ≠ 0 := fun h => hb (by rw [h]; exact Deep.zero _)
  obtain ⟨f, hf⟩ := fixed_series hdeg σ hσ hs (primitive_ratio hdeg σ hσ hb hx hs)
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (f - PowerSeries.C f.constantCoeff) = 0 by simp)
  refine ⟨f.constantCoeff, _, (ints k K).mul_mem hbi (ps_int g), ?_⟩
  rw [mul_left_comm (tpow k K 1) b, ← ps_X, ← map_mul, ← hg, map_sub, hf, mul_sub,
    mul_div_cancel₀ _ hb0]
  rfl

end Digits

section Residue

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable abbrev AtDepth (k : Type) [Field k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] (l : ℕ) (x : K) := Deep k (tpow k K l) x

theorem deep_shrink {l m : ℕ} {x : K} (h : l ≤ m) (hx : AtDepth k m x) : AtDepth k l x :=
  (tpow_dvd h).trans hx

theorem deep_cancel {l m : ℕ} {x : K} :
    AtDepth k (l+m) (tpow k K l*x) ↔ AtDepth k m x := by
  unfold AtDepth
  rw [tpow_add]
  exact Deep.cancel (tpow_ne k K l)

theorem deep_prod {l m : ℕ} {x y : K} (hx : AtDepth k l x) (hy : AtDepth k m y) :
    AtDepth k (l+m) (x*y) := by
  unfold AtDepth
  rw [tpow_add]
  exact hx.product hy

theorem digit_unique {b : K} (hb : ¬ AtDepth k 1 b) {x y : k}
    (he : AtDepth k 1 (b*digit k K x - b*digit k K y)) : x = y := by
  by_contra hn
  rw [← mul_sub, ← map_sub] at he
  apply hb
  have h := he.mul (digit_int (K := K) (x-y)⁻¹)
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hn), map_one, mul_one] at h
  exact h

noncomputable def centralRep (b : K) (p : k × k) :=
  b * digit k K p.1 + tpow k K 1 * (b * digit k K p.2)

noncomputable def horizontalRep (b : K) (p : k × k) :=
  digit k K p.1 + b * digit k K p.2

theorem central_int {b : K} (hb : b ∈ ints k K) (p : k × k) :
    centralRep b p ∈ ints k K :=
  (ints k K).add_mem ((ints k K).mul_mem hb (digit_int _))
    ((ints k K).mul_mem (tpow_mem _ _ _) ((ints k K).mul_mem hb (digit_int _)))

theorem horizontal_int {b : K} (hb : b ∈ ints k K) (p : k × k) :
    horizontalRep b p ∈ ints k K :=
  (ints k K).add_mem (digit_int _) ((ints k K).mul_mem hb (digit_int _))

theorem digit_fixed (σ : K ≃ₐ[LaurentSeries k] K) (x : k) : σ (digit k K x) = digit k K x :=
  σ.commutes _

theorem tpow_fixed (σ : K ≃ₐ[LaurentSeries k] K) (m : ℕ) :
    σ (tpow k K m) = tpow k K m := σ.commutes _

theorem central_trace (σ : K ≃ₐ[LaurentSeries k] K) {b : K} (hs : σ b = -b) (p : k × k) :
    σ (centralRep b p) = -centralRep b p := by
  simp only [centralRep, map_add, map_mul, hs, digit_fixed, tpow_fixed]
  ring

theorem central_unique {b : K} (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b)
    {p q : k × k} (he : AtDepth k 2 (centralRep b p - centralRep b q)) : p = q := by
  have hh : AtDepth k 1 (tpow k K 1 * (b*digit k K p.2 - b*digit k K q.2)) :=
    (Deep.self _).mul ((ints k K).sub_mem ((ints k K).mul_mem hi (digit_int _))
      ((ints k K).mul_mem hi (digit_int _)))
  have h₁ : p.1 = q.1 := by
    apply digit_unique hb
    convert (deep_shrink (by decide : 1 ≤ 2) he).sub hh using 1
    unfold centralRep
    ring
  apply Prod.ext h₁
  apply digit_unique hb
  apply (deep_cancel (l := 1) (m := 1)).mp
  convert he using 1
  unfold centralRep
  rw [h₁]
  ring

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem central_cover (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b) (hs : σ b = -b)
    {x : K} (hx : x ∈ ints k K) (hsx : σ x = -x) :
    ∃ p : k × k, AtDepth k 2 (x - centralRep b p) := by
  obtain ⟨a, y, hy, he⟩ := digit_decompose hdeg σ hσ hb hx
    (by rw [map_div₀, hsx, hs, neg_div_neg_eq]) hi
  have hsy : σ y = -y := by
    have h := congrArg σ he
    rw [map_sub, map_mul, map_mul, tpow_fixed, digit_fixed, hsx, hs] at h
    apply mul_left_cancel₀ (tpow_ne k K 1)
    rw [← h, mul_neg, ← he]
    ring
  obtain ⟨c, hc⟩ := digit_decompose hdeg σ hσ hb hy
    (by rw [map_div₀, hsy, hs, neg_div_neg_eq]) hi
  refine ⟨(a,c), ?_⟩
  change AtDepth k (1+1) (x - (b*digit k K a + tpow k K 1 * (b*digit k K c)))
  rw [← sub_sub, he, ← mul_sub]
  exact deep_cancel.mpr hc

variable [Fintype k]

theorem horizontal_cover (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b) (hs : σ b = -b)
    {x : K} (hx : x ∈ ints k K) :
    ∃ p : k × k, AtDepth k 1 (x - horizontalRep b p) := by
  obtain ⟨h2, hi2⟩ := odd_two (K := K) ho
  let y := (x + σ x) * 2⁻¹
  let z := (x - σ x) * 2⁻¹
  have hy : y ∈ ints k K := (ints k K).mul_mem ((ints k K).add_mem hx (conjugate_integral σ hx)) hi2
  have hz : z ∈ ints k K := (ints k K).mul_mem ((ints k K).sub_mem hx (conjugate_integral σ hx)) hi2
  have hsy : σ y = y := by simp only [y, map_mul, map_add, map_inv₀, map_ofNat, aut_involutive hdeg σ x]; ring
  have hsz : σ z = -z := by simp only [z, map_mul, map_sub, map_inv₀, map_ofNat, aut_involutive hdeg σ x]; ring
  obtain ⟨a, ha⟩ := digit_decompose hdeg σ hσ (tpow_proper hdeg σ hσ) hy
    (by rw [div_one, hsy]) (Subring.one_mem _)
  obtain ⟨c, hc⟩ := digit_decompose hdeg σ hσ hb hz
    (by rw [map_div₀, hsz, hs, neg_div_neg_eq]) hi
  have he : y+z = x := by unfold y z; field_simp; ring
  refine ⟨(a,c), ?_⟩
  convert ha.add hc using 1
  change x - (digit k K a + b*digit k K c) = _
  linear_combination -he

omit [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem horizontal_unique (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hb : ¬ AtDepth k 1 b) (hs : σ b = -b) {p q : k × k}
    (he : AtDepth k 1 (horizontalRep b p - horizontalRep b q)) : p = q := by
  obtain ⟨h2, hi2⟩ := odd_two (K := K) ho
  have h := he.conj σ (tpow_fixed σ 1)
  simp only [horizontalRep, map_sub, map_add, map_mul, digit_fixed, hs] at h
  apply Prod.ext
  · apply digit_unique (tpow_proper hdeg σ hσ)
    convert (he.add h).mul hi2 using 1
    unfold horizontalRep
    field_simp
    ring
  · apply digit_unique hb
    convert (he.sub h).mul hi2 using 1
    unfold horizontalRep
    field_simp
    ring

end Residue

section EquivRoot

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K}

theorem root_of_two {z : K} (hz : z ∈ ints k K) (he : σ z + z = 0) :
    ∃ u : unip σ 0, u.val.val.val = !![1,z;0,1] := by
  obtain ⟨v, _, hv⟩ := lower_two σ (-z) ((ints k K).neg_mem hz)
    (by rw [map_neg, ← neg_add, he, neg_zero])
  obtain ⟨w, _, hw⟩ := swap_two σ
  let g := w*v*w
  have h : g.val.val = !![1,z;0,1] := by
    change w.val.val * v.val.val * w.val.val = _
    rw [hv, hw, neg_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨g, Subgroup.subset_closure ?_⟩, h⟩
  refine ⟨Subgroup.subset_closure ?_, ?_, fun i => Fin.elim0 i⟩
  · intro i hi
    rw [h]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    · rfl
  · intro i; rw [h]; fin_cases i <;> rfl

theorem map_iff_two {e : unip σ 0 ≃* unip σ 0} (he : Dilates e)
    (l : ℕ) {u : unip σ 0} {z : K} (hu : u.val.val.val = !![1,z;0,1]) :
    u ∈ (rootLevel σ 0 l).map e.toMonoidHom ↔ AtDepth k (l+2) z := by
  obtain ⟨z', hz', hu'⟩ := root_two (e.symm u)
  have h := he.two hu'
  rw [e.apply_symm_apply, hu] at h
  have heq : z = tpow k K 2 * z' := congrArg (fun A => A 0 1) h
  rw [heq, Nat.add_comm l, deep_cancel, AtDepth, ← rootLevel_two hu' hz' l]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (e.symm_apply_apply v).symm ▸ hv
  · exact fun hv => ⟨_, hv, e.apply_symm_apply u⟩

theorem class_two {e : unip σ 0 ≃* unip σ 0} (he : Dilates e)
    {l : ℕ} {u v : rootLevel σ 0 l} {z z' : K}
    (hu : u.val.val.val.val = !![1,z;0,1]) (hv : v.val.val.val.val = !![1,z';0,1]) :
    (u : rootLevel σ 0 l ⧸ ((rootLevel σ 0 l).map e.toMonoidHom).subgroupOf
      (rootLevel σ 0 l)) = v ↔ AtDepth k (l+2) (z'-z) := by
  obtain ⟨y, _, hy⟩ := root_two (u.val⁻¹*v.val)
  have hh := congrArg (fun a : unip σ 0 => a.val.val.val) (mul_inv_cancel_left u.val v.val)
  change u.val.val.val.val * (u.val⁻¹*v.val).val.val.val = v.val.val.val.val at hh
  rw [hu, hv, hy] at hh
  have h := congrArg (fun A => A 0 1) hh
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  have h' : z'-z = y := by linear_combination -h
  rw [h', QuotientGroup.eq]
  exact map_iff_two he l hy

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem root_of_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {x z : K} (hz : z ∈ ints k K) (he : σ z + σ x*x + z = 0) :
    ∃ u : unip σ 1, u.val.val.val = up3 σ x z := by
  have hs := aut_involutive hdeg σ z
  obtain ⟨v, _, hv⟩ := lower_three hdeg σ hσ (-x) (σ z) (conjugate_integral σ hz)
    (by rw [hs, map_neg, neg_mul_neg]; linear_combination he)
  obtain ⟨w, _, hw⟩ := swap_three σ
  let g := w*v*w
  have h : g.val.val = up3 σ x z := by
    change w.val.val * v.val.val * w.val.val = _
    rw [hv, hw, neg_neg, hs, map_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up3, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨⟨g, Subgroup.subset_closure ?_⟩, h⟩
  refine ⟨Subgroup.subset_closure ?_, ?_, fun i j hij => by omega⟩
  · intro i hi
    rw [h]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    · rfl
    · rfl
  · intro i; rw [h]; fin_cases i <;> rfl

theorem map_iff_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {e : unip σ 1 ≃* unip σ 1} (he : Dilates e)
    (l : ℕ) {u : unip σ 1} {x z : K} (hu : u.val.val.val = up3 σ x z) :
    u ∈ (rootLevel σ 1 l).map e.toMonoidHom ↔ AtDepth k (l+1) x ∧ AtDepth k (l+2) z := by
  obtain ⟨x', z', hz', hu'⟩ := root_three (e.symm u)
  have h := he.three hu'
  rw [e.apply_symm_apply, hu] at h
  have hx' : x = tpow k K 1 * x' := congrArg (fun A => A 1 2) h
  have heq : z = tpow k K 2 * z' := congrArg (fun A => A 0 2) h
  rw [hx', heq, Nat.add_comm l 1, Nat.add_comm l 2, deep_cancel, deep_cancel,
    ← rootLevel_three hdeg hσ hu' hz' l]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (e.symm_apply_apply v).symm ▸ hv
  · exact fun hv => ⟨_, hv, e.apply_symm_apply u⟩

theorem class_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {e : unip σ 1 ≃* unip σ 1} (he : Dilates e)
    {l : ℕ} (hl : 1 ≤ l) {u v : rootLevel σ 1 l} {x z x' z' : K}
    (hu : u.val.val.val.val = up3 σ x z) (hv : v.val.val.val.val = up3 σ x' z')
    (hx : AtDepth k l x) :
    (u : rootLevel σ 1 l ⧸ ((rootLevel σ 1 l).map e.toMonoidHom).subgroupOf
      (rootLevel σ 1 l)) = v ↔ AtDepth k (l+1) (x'-x) ∧ AtDepth k (l+2) (z'-z) := by
  obtain ⟨a, b, _, hy⟩ := root_three (u.val⁻¹*v.val)
  have hh := congrArg (fun t : unip σ 1 => t.val.val.val) (mul_inv_cancel_left u.val v.val)
  change u.val.val.val.val * (u.val⁻¹*v.val).val.val.val = v.val.val.val.val at hh
  rw [hu, hv, hy] at hh
  have ha := congrArg (fun A => A 1 2) hh
  have hb := congrArg (fun A => A 0 2) hh
  simp [up3, Matrix.mul_apply, Fin.sum_univ_three] at ha hb
  have ha' : x'-x = a := by linear_combination -ha
  have hb' : z'-z = b - σ x * a := by linear_combination -hb
  rw [ha', hb', QuotientGroup.eq]
  change u.val⁻¹*v.val ∈ (rootLevel σ 1 l).map e.toMonoidHom ↔ _
  rw [map_iff_three hdeg hσ he l hy]
  refine and_congr_right fun h => ?_
  have hd : AtDepth k (l+2) (σ x * a) :=
    deep_shrink (by omega : l+2 ≤ l+(l+1)) (deep_prod (hx.conj σ (tpow_fixed σ l)) h)
  exact ⟨fun hb => hb.sub hd, fun hh => by simpa only [sub_add_cancel] using hh.add hd⟩

end EquivRoot

section Counting

theorem quotient_count {G ι : Type} [Group G] {D H : Subgroup G}
    (u : ι → D) (hinj : ∀ i j, (u i : D ⧸ H.subgroupOf D) = u j → i = j)
    (hsurj : ∀ v : D, ∃ i, (u i : D ⧸ H.subgroupOf D) = v) :
    H.relIndex D = Nat.card ι := by
  let f := fun i => (u i : D ⧸ H.subgroupOf D)
  have h : Function.Bijective f := by
    refine ⟨fun {i j} => hinj i j, fun v => ?_⟩
    obtain ⟨i, hi⟩ := hsurj v.out
    exact ⟨i, hi.trans (QuotientGroup.out_eq' v)⟩
  exact (Nat.card_congr (Equiv.ofBijective f h)).symm

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K}

omit [Fintype k] in
theorem scaled_central_cover (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b) (hs : σ b = -b)
    {l : ℕ} {z : K} (hz : AtDepth k l z) (he : σ z = -z) :
    ∃ p : k × k, AtDepth k (l+2) (z - tpow k K l * centralRep b p) := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [map_mul, tpow_fixed, ← mul_neg] at he
  obtain ⟨p, hp⟩ := central_cover hdeg σ hσ hi hb hs hx (mul_left_cancel₀ (tpow_ne k K l) he)
  exact ⟨p, by rw [← mul_sub]; exact deep_cancel.mpr hp⟩

theorem index_two (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) : DilationIndex σ 0 := by
  obtain ⟨b, hi, _, hs, hb⟩ := primitive_trace hdeg σ hσ
  intro l _ e he
  let Z := fun p : k × k => tpow k K l * centralRep b p
  have hrep (p : k × k) : ∃ u : rootLevel σ 0 l, u.val.val.val.val = !![1,Z p;0,1] := by
    have hz : AtDepth k l (Z p) := (Deep.self _).mul (central_int hi p)
    have ht : σ (Z p) + Z p = 0 := by
      unfold Z
      rw [map_mul, tpow_fixed, central_trace σ hs, mul_neg, neg_add_cancel]
    obtain ⟨u, hu⟩ := root_of_two (hz.mem (tpow_mem _ _ _)) ht
    exact ⟨⟨u, (rootLevel_two hu ht l).mpr hz⟩, hu⟩
  choose u hu using hrep
  have hc : Nat.card (k × k) = Fintype.card k ^ (2 * (0+1)) := by
    simp [Nat.card_eq_fintype_card, sq]
  rw [← hc]
  refine quotient_count u ?_ ?_
  · intro p q h
    have hh := (class_two he (hu p) (hu q)).mp h
    unfold Z at hh
    rw [← mul_sub, deep_cancel] at hh
    exact (central_unique hi hb hh).symm
  · intro v
    obtain ⟨z, ht, hv⟩ := root_two v.val
    have hz := (rootLevel_two hv ht l).mp v.property
    obtain ⟨p, hp⟩ := scaled_central_cover hdeg hσ hi hb hs hz (eq_neg_of_add_eq_zero_left ht)
    exact ⟨p, (class_two he (hu p) hv).mpr hp⟩

end Counting

section CountingThree

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {l : ℕ}

noncomputable def halfNorm (σ : K ≃ₐ[LaurentSeries k] K) (x : K) := σ x * x * 2⁻¹

theorem half_deep (ho : Fintype.card k % 2 = 1) (σ : K ≃ₐ[LaurentSeries k] K)
    {x : K} (hx : AtDepth k l x) : AtDepth k l (halfNorm σ x) :=
  (hx.mul' (conjugate_integral σ (hx.mem (tpow_mem _ _ _)))).mul (odd_two ho).2

theorem half_difference (ho : Fintype.card k % 2 = 1) (σ : K ≃ₐ[LaurentSeries k] K)
    (hl : 1 ≤ l) {x x' : K} (hx : AtDepth k l x) (hx' : AtDepth k l x')
    (h : AtDepth k (l+1) (x'-x)) :
    AtDepth k (l+2) (halfNorm σ x' - halfNorm σ x) := by
  have h₁ := deep_prod (hx'.conj σ (tpow_fixed σ l)) h
  have h₂ := deep_prod hx (h.conj σ (tpow_fixed σ (l+1)))
  have hh := (h₁.add h₂).mul (odd_two (K := K) ho).2
  convert deep_shrink (by omega : l+2 ≤ l+(l+1)) hh using 1
  rw [map_sub]
  unfold halfNorm
  ring

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

omit [Fintype k] in
theorem half_fixed (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (x : K) : σ (halfNorm σ x) = halfNorm σ x := by
  simp only [halfNorm, map_mul, map_inv₀, map_ofNat, aut_involutive hdeg σ x]
  ring

omit [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem half_twice (ho : Fintype.card k % 2 = 1)
    (σ : K ≃ₐ[LaurentSeries k] K) (x : K) :
    halfNorm σ x + halfNorm σ x = σ x * x := by
  have h := (odd_two (K := K) ho).1
  unfold halfNorm
  field_simp
  ring

theorem index_three (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) : DilationIndex σ 1 := by
  obtain ⟨b, hi, _, hs, hb⟩ := primitive_trace hdeg σ hσ
  intro l hl e he
  let I := (k × k) × (k × k)
  let X := fun p : I => tpow k K l * horizontalRep b p.1
  let Y := fun p : I => tpow k K l * centralRep b p.2
  let Z := fun p : I => Y p - halfNorm σ (X p)
  have hx (p : I) : AtDepth k l (X p) := (Deep.self _).mul (horizontal_int hi p.1)
  have hy (p : I) : AtDepth k l (Y p) := (Deep.self _).mul (central_int hi p.2)
  have hz (p : I) : AtDepth k l (Z p) := (hy p).sub (half_deep ho σ (hx p))
  have hrep (p : I) : ∃ u : rootLevel σ 1 l, u.val.val.val.val = up3 σ (X p) (Z p) := by
    have ht : σ (Z p) + σ (X p) * X p + Z p = 0 := by
      have ht' : σ (Y p) = -Y p := by
        unfold Y
        rw [map_mul, tpow_fixed, central_trace σ hs, mul_neg]
      unfold Z
      rw [map_sub, ht', half_fixed hdeg, ← half_twice ho]
      ring
    obtain ⟨u, hu⟩ := root_of_three hdeg hσ ((hz p).mem (tpow_mem _ _ _)) ht
    exact ⟨⟨u, (rootLevel_three hdeg hσ hu ht l).mpr ⟨hx p, hz p⟩⟩, hu⟩
  choose u hu using hrep
  have hc : Nat.card I = Fintype.card k ^ (2 * (1+1)) := by
    simp only [I, Nat.card_eq_fintype_card, Fintype.card_prod]
    ring
  rw [← hc]
  refine quotient_count u ?_ ?_
  · intro p q h
    obtain ⟨h₁, h₂⟩ := (class_three hdeg hσ he hl (hu p) (hu q) (hx p)).mp h
    have h₃ : AtDepth k (l+2) (Y q - Y p) := by
      convert h₂.add (half_difference ho σ hl (hx p) (hx q) h₁) using 1
      unfold Z
      ring
    unfold X at h₁
    unfold Y at h₃
    rw [← mul_sub, deep_cancel] at h₁ h₃
    exact Prod.ext (horizontal_unique ho hdeg σ hσ hb hs h₁).symm
      (central_unique hi hb h₃).symm
  · intro v
    obtain ⟨x, z, ht, hv⟩ := root_three v.val
    obtain ⟨h₁, h₂⟩ := (rootLevel_three hdeg hσ hv ht l).mp v.property
    have h₃ : AtDepth k l (z+halfNorm σ x) := h₂.add (half_deep ho σ h₁)
    have h₄ : σ (z+halfNorm σ x) = -(z+halfNorm σ x) := by
      rw [map_add, half_fixed hdeg]
      linear_combination ht + half_twice ho σ x
    obtain ⟨c, hc⟩ := scaled_central_cover hdeg hσ hi hb hs h₃ h₄
    have hh : ∃ a : k × k, AtDepth k (l+1) (x - tpow k K l * horizontalRep b a) := by
      obtain ⟨y, hy, hy'⟩ := h₁
      obtain ⟨a, ha⟩ := horizontal_cover ho hdeg σ hσ hi hb hs hy
      exact ⟨a, by rw [hy', ← mul_sub]; exact deep_cancel.mpr ha⟩
    obtain ⟨a, ha⟩ := hh
    let p : I := (a,c)
    have ha' : AtDepth k (l+1) (x-X p) := ha
    refine ⟨p, (class_three hdeg hσ he hl (hu p) hv (hx p)).mpr ⟨ha', ?_⟩⟩
    have hc' : AtDepth k (l+2) (z + halfNorm σ x - Y p) := hc
    convert hc'.sub (half_difference ho σ hl (hx p) h₁ ha') using 1
    unfold Z
    ring

theorem dilation_index (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {n : ℕ} (hn : n < 2) : DilationIndex σ n := by
  interval_cases n
  · exact index_two hdeg hσ
  · exact index_three ho hdeg hσ

end CountingThree

section Pair

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ}

theorem intertwiner_pair (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w : bigU σ n} (hw : Weyl w)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hs : SmoothAt k χ c) :
    ∃ (Q : Polynomial ℂ), ∃ M Mdual, Q ≠ 0 ∧
      factor (χ (squareT k K) : ℂ) ∣ Q ∧ factor (ψ (squareT k K) : ℂ) ∣ Q ∧
      (∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1) ∧
      Intertwines τ w χ Q M ∧ Intertwines τ w ψ Q Mdual := by
  have hi := dilation_index ho hdeg hσ hn
  have hψu : ‖(ψ (squareT k K) : ℂ)‖ = 1 := by
    rw [hψ, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  obtain ⟨Q, hQ, hd, hd', hm⟩ :=
    common_denominator (χ (squareT k K) : ℂ) (ψ (squareT k K) : ℂ)
  obtain ⟨M, hM⟩ := intertwines_of_index ho hdeg hσ hn hw hscalar hc hc0 hsc hs
    (hχ _) hd hm hi
  obtain ⟨M', hM'⟩ := intertwines_of_index ho hdeg hσ hn hw hscalar hc hc0 hsc
    (smooth_dual hψ hsc hs) hψu hd' hm hi
  exact ⟨Q, M, M', hQ, hd, hd', hm, hM, hM'⟩

def ScalarIdentity (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (χ ψ : Kˣ →* ℂˣ)
    (Q : Polynomial ℂ) (M Mdual : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V) : Prop :=
  ∃ (j : ℤ) (P R : Polynomial ℂ), P ≠ 0 ∧ R ≠ 0 ∧
    ∀ f, Flat τ χ f → ∀ s : ℂ, Q.eval (parameter (Fintype.card k) s) ≠ 0 →
      Q.eval ((Fintype.card k : ℂ) ^ s) ≠ 0 → R.eval (parameter (Fintype.card k) s) ≠ 0 →
      ∀ f', Flat τ ψ f' → (∀ v ∈ bigK σ n, f' (-s) v = M f s v) →
        ∀ g, Mdual f' (-s) g = (parameter (Fintype.card k) s ^ j *
          (P.eval (parameter (Fintype.card k) s) / R.eval (parameter (Fintype.card k) s))) • f s g

end Pair

def PlancherelOnly : Prop :=
  ∀ {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
    [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
    {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {w : bigU σ n},
    Fintype.card k % 2 = 1 → Module.finrank (LaurentSeries k) K = 2 →
    σ ≠ AlgEquiv.refl → n < 2 → Weyl w → Module.finrank ℂ V = 1 →
    (∃ ξ : smallGroup σ n →* ℂˣ, ξ.ker.FiniteIndex ∧ (∀ g, ‖(ξ g : ℂ)‖ = 1) ∧
      ∀ g v, τ g v = (ξ g : ℂ) • v) →
    (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) → (∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹) →
    (∃ c ∈ ints k K, c ≠ 0 ∧ σ c = c ∧ SmoothAt k χ c) →
    (∃ d ∈ ints k K, d ≠ 0 ∧ σ d = d ∧ TorusFix τ d) →
    ((∃ f, Flat τ χ f ∧ f ≠ 0) ∨ (∃ f, Flat τ ψ f ∧ f ≠ 0)) →
    ∀ (Q : Polynomial ℂ) M Mdual, Q ≠ 0 →
      factor (χ (squareT k K) : ℂ) ∣ Q → factor (ψ (squareT k K) : ℂ) ∣ Q →
      (∀ (z : ℂ) (P : Polynomial ℂ), Q.rootMultiplicity z ≤ P.rootMultiplicity z + 1) →
      Intertwines τ w χ Q M → Intertwines τ w ψ Q Mdual → ScalarIdentity τ χ ψ Q M Mdual

theorem low_rank_of_plancherel (hpl : PlancherelOnly) : LowRankCases := by
  intro k _ _ ho K _ _ _ hdeg _ σ hσ n F q O_F O_K J U K0 Jn Un Un0 P
    midIdx N N0 normK isLevi isW0 χ hχ hχs V _ _ τ _ _ _ _ _ hn hd hξ _ w hw
    FlatSec ψ IsIntertwiner hsec
  have hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v := by
    obtain ⟨ξ, _, _, he⟩ := hξ
    exact fun h => ⟨ξ h, he h⟩
  have hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹ := fun _ => rfl
  obtain ⟨c, hc, hc0, hsc, hs⟩ := smooth_conductor σ χ hχs
  have hτ : ∃ d ∈ ints k K, d ≠ 0 ∧ σ d = d ∧ TorusFix τ d := by
    rcases hsec with ⟨f, hf, hne⟩ | ⟨f, hf, hne⟩
    · exact Flat.torus_fix ho hdeg hσ hn hscalar hc hc0 hsc hs hf hne
    · exact Flat.torus_fix ho hdeg hσ hn hscalar hc hc0 hsc (smooth_dual hψ hsc hs) hf hne
  obtain ⟨Q, M, Mdual, hQ, ha, hb, hm, hM, hM'⟩ :=
    intertwiner_pair ho hdeg hσ hn hw hscalar hχ hψ hc hc0 hsc hs
  obtain ⟨j, A, B, hA, hB, he⟩ := hpl ho hdeg hσ hn hw hd hξ hχ hψ
    ⟨c, hc, hc0, hsc, hs⟩ hτ hsec Q M Mdual hQ ha hb hm hM hM'
  exact ⟨Q, M, Mdual, j, A, B, hQ, hA, hB, hM, hM', he⟩

theorem reduce_to_scalar (hpl : PlancherelOnly) : FrozenStatement :=
  reduction (low_rank_of_plancherel hpl)

section Volume

variable {G : Type} [Group G]

/-- The relative volume of B when A has volume one. -/
noncomputable def ratio (A B : Subgroup G) : ℂ :=
  (A.relIndex B : ℂ) / (B.relIndex A : ℂ)

theorem ratio_self (A : Subgroup G) : ratio A A = 1 := by simp [ratio]

theorem ratio_ne {A B : Subgroup G} (h : A.Commensurable B) : ratio A B ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr h.1.relIndex_ne_zero)
    (Nat.cast_ne_zero.mpr h.2.relIndex_ne_zero)

theorem ratio_common {A B C : Subgroup G} (_h : A.Commensurable B)
    (hCA : C ≤ A) (hCB : C ≤ B) (hC : C.relIndex A ≠ 0) :
    ratio A B = (C.relIndex B : ℂ) / (C.relIndex A : ℂ) := by
  have ha : C.relIndex (A ⊓ B) * B.relIndex A = C.relIndex A := by
    rw [← Subgroup.inf_relIndex_left A B]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hCA hCB) inf_le_left
  have hb : C.relIndex (A ⊓ B) * A.relIndex B = C.relIndex B := by
    rw [← Subgroup.inf_relIndex_right A B]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hCA hCB) inf_le_right
  have hn := left_ne_zero_of_mul (ha.trans_ne hC)
  have hn' : (C.relIndex (A ⊓ B) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← ha, ← hb, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hn']
  rfl

theorem ratio_trans {A B C : Subgroup G} (hAB : A.Commensurable B)
    (hBC : B.Commensurable C) : ratio A B * ratio B C = ratio A C := by
  let D := (A ⊓ B) ⊓ C
  have hAC := hAB.trans hBC
  have hDA : D ≤ A := inf_le_left.trans inf_le_left
  have hDB : D ≤ B := inf_le_left.trans inf_le_right
  have hDC : D ≤ C := inf_le_right
  have hn : D.Commensurable B :=
    (hAB.inf_left (.refl B)).inf_left hBC.symm
  have hna := (hn.trans hAB.symm).1.relIndex_ne_zero
  have hnb := hn.1.relIndex_ne_zero
  have hb : (D.relIndex B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnb
  rw [ratio_common hAB hDA hDB hna, ratio_common hBC hDB hDC hnb,
    ratio_common hAC hDA hDC hna]
  field_simp

theorem ratio_map (A B : Subgroup G) (e : G ≃* G) :
    ratio (A.map e.toMonoidHom) (B.map e.toMonoidHom) = ratio A B := by
  unfold ratio
  rw [Subgroup.relIndex_map_map_of_injective _ _ e.injective,
    Subgroup.relIndex_map_map_of_injective _ _ e.injective]

theorem ratio_refine {A B C : Subgroup G} (hAB : A.Commensurable B)
    (hCB : C ≤ B) (hC : C.relIndex B ≠ 0) :
    ratio A C * (C.relIndex B : ℂ) = ratio A B := by
  have hCB' : C.Commensurable B := ⟨⟨hC⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr hCB]; decide⟩⟩
  have h := ratio_trans (hAB.trans hCB'.symm) hCB'
  simpa only [ratio, Subgroup.relIndex_eq_one.mpr hCB, Nat.cast_one, div_one] using h

theorem quotient_sum_refine {A B C : Subgroup G} (hAB : A.Commensurable B)
    (hCB : C ≤ B) (hC : C.relIndex B ≠ 0) (F : G → ℂ)
    (hF : ∀ x y : G, x⁻¹*y ∈ B → F x = F y) (z : ℂ) :
    HasSum (fun x : G ⧸ B => ratio A B * F (Quotient.out x)) z ↔
    HasSum (fun x : G ⧸ C => ratio A C * F (Quotient.out x)) z := by
  let I := B ⧸ C.subgroupOf B
  have hI : Nat.card I = C.relIndex B := rfl
  have : Finite I := Nat.finite_of_card_ne_zero (hI.trans_ne hC)
  let : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = C.relIndex B := by rw [← Nat.card_eq_fintype_card]; exact hI
  let E : (G ⧸ C) ≃ (G ⧸ B) × I := Subgroup.quotientEquivProdOfLE hCB
  let f := fun x : G ⧸ B => ratio A C * F x.out
  let g := fun y : (G ⧸ B) × I => f y.1
  have he : (fun x : G ⧸ C => ratio A C * F (Quotient.out x)) = g ∘ E := by
    funext x
    change ratio A C * F x.out = ratio A C * F ((E x).1.out)
    congr 1
    apply hF
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq']
    have hh : (E ((x.out : G) : G ⧸ C)).1 = (x.out : G ⧸ B) := rfl
    rw [QuotientGroup.out_eq'] at hh
    exact hh.symm
  rw [he, E.hasSum_iff]
  have ht (x : G ⧸ B) : HasSum (fun i : I => g (x,i)) (ratio A B * F x.out) := by
    convert hasSum_fintype (fun i : I => g (x,i)) using 1
    simp only [g, f, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      ← ratio_refine hAB hCB hC]
    ring
  constructor
  · intro hh
    have hne := ratio_ne hAB
    have hf : Summable f := by
      have hg := hh.summable.mul_left (ratio A C / ratio A B)
      convert hg using 1
      funext x
      unfold f
      field_simp
    have hg : Summable g := by
      have h := (summable_norm_iff.mpr hf).mul_of_nonneg
        (hasSum_fintype (fun _ : I => (1 : ℝ))).summable (fun _ => norm_nonneg _)
        (fun _ => zero_le_one)
      apply Summable.of_norm
      simpa only [g, mul_one] using h
    have hz : ∑' y, g y = z := by
      rw [hg.tsum_prod, ← hh.tsum_eq]
      exact tsum_congr fun x => (ht x).tsum_eq
    exact hz ▸ hg.hasSum
  · intro hh
    have hg : Summable (fun x => ∑' i : I, g (x,i)) := hh.summable.prod
    have heq : (fun x : G ⧸ B => ∑' i : I, g (x,i)) =
        (fun x : G ⧸ B => ratio A B * F x.out) := funext fun x => (ht x).tsum_eq
    rw [← heq]
    have hz := hh.summable.tsum_prod
    rw [hh.tsum_eq] at hz
    rw [hz]
    exact hg.hasSum

end Volume

section Continuation

open Polynomial

variable {q : ℕ} {Q : Polynomial ℂ} {F G : ℂ → ℂ}

theorem parameter_inj_nat (hq : 1 < q) :
    Function.Injective (fun n : ℕ => parameter q (n : ℂ)) := by
  intro m n h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have he := congrArg norm h
  simp only [parameter, Complex.cpow_neg, Complex.cpow_natCast, norm_inv, norm_pow,
    Complex.norm_natCast, inv_inj] at he
  exact (pow_right_strictMono₀ hq').injective he

theorem parameter_infinite (hq : 1 < q) (R : ℝ) :
    Set.Infinite {x : ℂ | ∃ s : ℂ, R < s.re ∧ parameter q s = x} := by
  obtain ⟨m, hm⟩ := exists_nat_gt R
  let e := fun n : ℕ => parameter q ((↑(m+n : ℕ)) : ℂ)
  have hi : Function.Injective e := by
    intro i j h
    have he := parameter_inj_nat hq (show parameter q ((↑(m+i : ℕ)) : ℂ) =
      parameter q ((↑(m+j : ℕ)) : ℂ) from h)
    omega
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨↑(m+n : ℕ), ?_, rfl⟩
  rw [Complex.natCast_re]
  exact hm.trans_le (by exact_mod_cast Nat.le_add_right m n)

def WithDen (q : ℕ) (Q : Polynomial ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ A : ℂ → ℂ, Laurent q A ∧ ∀ s, Q.eval (parameter q s) ≠ 0 →
    F s = A s / Q.eval (parameter q s)

theorem WithDen.of_eval {j : ℤ} {P : Polynomial ℂ}
    (h : ∀ s, Q.eval (parameter q s) ≠ 0 → F s =
      parameter q s ^ j * (P.eval (parameter q s) / Q.eval (parameter q s))) :
    WithDen q Q F := by
  refine ⟨_, ⟨j, P, fun s => rfl⟩, ?_⟩
  intro s hs
  rw [h s hs, mul_div_assoc]

theorem WithDen.sub (hF : WithDen q Q F) (hG : WithDen q Q G) (hq : 1 < q) :
    WithDen q Q (fun s => F s - G s) := by
  obtain ⟨A, hA, he⟩ := hF
  obtain ⟨B, hB, he'⟩ := hG
  exact ⟨_, hA.sub hB hq, fun s hs => by simp only [he s hs, he' s hs, sub_div]⟩

theorem WithDen.mul_laurent (hF : WithDen q Q F) (hG : Laurent q G) (hq : 1 < q) :
    WithDen q Q (fun s => G s * F s) := by
  obtain ⟨A, hA, he⟩ := hF
  exact ⟨_, hG.mul hA hq, fun s hs => by simp only [he s hs, mul_div_assoc]⟩

theorem WithDen.vanish (hF : WithDen q Q F) (hq : 1 < q) (hQ : Q ≠ 0)
    (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = 0) :
    ∀ s, Q.eval (parameter q s) ≠ 0 → F s = 0 := by
  obtain ⟨A, ⟨j, P, hP⟩, he⟩ := hF
  have hPQ : P * Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (parameter_infinite hq R).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_ofPred_eq, IsRoot.def, eval_mul]
    by_cases hz : Q.eval (parameter q s) = 0
    · rw [hz, mul_zero]
    have h₁ := h s hs
    rw [he s hz, hP] at h₁
    have h₂ := (div_eq_zero_iff.mp h₁).resolve_right hz
    rw [(mul_eq_zero.mp h₂).resolve_left (zpow_ne_zero _ (parameter_ne hq s)), zero_mul]
  have hp := (mul_eq_zero.mp hPQ).resolve_right hQ
  intro s hs
  rw [he s hs, hP, hp, eval_zero, mul_zero, zero_div]

theorem WithDen.agree (hF : WithDen q Q F) (hG : WithDen q Q G)
    (hq : 1 < q) (hQ : Q ≠ 0) (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = G s) :
    ∀ s, Q.eval (parameter q s) ≠ 0 → F s = G s := by
  intro s hs
  exact sub_eq_zero.mp ((hF.sub hG hq).vanish hq hQ R
    (fun t ht => sub_eq_zero.mpr (h t ht)) s hs)

end Continuation

section CompactIndex

variable {G : Type} [Group G]

theorem fiber_commensurable (C N L : Subgroup G) (hL : L ≤ C)
    (hi : (L.subgroupOf C).FiniteIndex) (g : G)
    (hg : C.Commensurable (C.map (MulAut.conj g).toMonoidHom)) :
    (C.comap N.subtype).Commensurable (fiber N L g) := by
  have h : C.Commensurable L := ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr hL]; decide⟩, ⟨hi.index_ne_zero⟩⟩
  exact (hg.trans (h.map (MulAut.conj g).toMonoidHom)).comap N.subtype

theorem fiber_le {N L H : Subgroup G} (h : H ≤ L) (g : G) :
    fiber N H g ≤ fiber N L g := Subgroup.comap_mono (Subgroup.map_mono h)

theorem common_weight_sum {C N L B : Subgroup G} (g w : G)
    (hL : L ≤ C) (hi : (L.subgroupOf C).FiniteIndex)
    (hg : C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    (hB : B ≤ L) (hbi : (B.subgroupOf C).FiniteIndex)
    (F : G → ℂ) (hF : ∀ x, ∀ l ∈ L, F (x*l) = F x) (z : ℂ) :
    HasSum (fun i : N ⧸ fiber N L g => weight C N L g * F (w * (Quotient.out i).val * g)) z ↔
    HasSum (fun i : N ⧸ fiber N B g => weight C N B g * F (w * (Quotient.out i).val * g)) z := by
  have h := fiber_commensurable C N L hL hi g hg
  have h' := fiber_commensurable C N B (hB.trans hL) hbi g hg
  exact quotient_sum_refine h (fiber_le hB g) (h'.symm.trans h).1.relIndex_ne_zero
    (fun x => F (w*x.val*g)) (fun x y he => fiber_congr N L F hF w g x y (QuotientGroup.eq.mpr he)) z

end CompactIndex

section SmallConjugates

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem close_conjugates (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) (l : ℕ) :
    ∃ m : ℕ, ∀ u ∈ congruence σ n (tpow k K m), Near (tpow k K l) (g*u*g⁻¹) := by
  classical
  let f := fun p : (Fin (n+2) × Fin (n+2)) × (Fin (n+2) × Fin (n+2)) =>
    g.val.val p.1.1 p.1.2 * (g⁻¹).val.val p.2.1 p.2.2
  choose b hb using fun p => eventually_deep hdeg hσ (f p) l
  let m := Finset.univ.sup b
  refine ⟨m, ?_⟩
  intro u hu i j
  change Deep k _ ((g.val.val * u.val.val * (g⁻¹).val.val - 1) i j)
  rw [show g.val.val * u.val.val * (g⁻¹).val.val - 1 =
      g.val.val * (u.val.val - 1) * (g⁻¹).val.val by
    rw [mul_sub, mul_one, sub_mul, show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv],
    Matrix.mul_apply]
  apply deep_sum
  intro a _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply deep_sum
  intro c _
  obtain ⟨y, hy, he⟩ := hu.2 c a
  have hd := hb ((i,c),(a,j)) m (Finset.le_sup (f := b) (Finset.mem_univ _))
  rw [he]
  convert hd.mul hy using 1
  dsimp only [f]
  ring

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem near_integral {g : bigU σ n} {r : K} (hr : r ∈ ints k K) (hg : Near r g) (i j) :
    g.val.val i j ∈ ints k K := by
  have h := (hg i j).mem hr
  rw [Matrix.sub_apply] at h
  have h' : (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i j ∈ ints k K := by
    rw [Matrix.one_apply]; split <;> simp
  simpa only [sub_add_cancel] using (ints k K).add_mem h h'

theorem small_conjugate (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) (l : ℕ) :
    ∃ m : ℕ, ∀ u ∈ congruence σ n (tpow k K m), g*u*g⁻¹ ∈ congruence σ n (tpow k K l) := by
  obtain ⟨m, hm⟩ := close_conjugates hdeg hσ g l
  refine ⟨m, fun u hu => ⟨?_, hm u hu⟩⟩
  let a := g*u*g⁻¹
  have ha : Near (tpow k K l) a := hm u hu
  have hb : Near (tpow k K l) a⁻¹ := by
    unfold a
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact hm u⁻¹ ((congruence _ _ _).inv_mem hu)
  obtain ⟨v, hv, he⟩ := compact_matrix σ a.val.val (a⁻¹).val.val
    (near_integral (tpow_mem _ _ _) ha) (near_integral (tpow_mem _ _ _) hb)
    a.val.val_inv (preserves σ (form n K) a.property)
  have heq : v = a := Subtype.ext (Units.ext he)
  change a ∈ bigK σ n
  exact heq ▸ hv

theorem compact_commensurable (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) :
    (bigK σ n).Commensurable ((bigK σ n).map (MulAut.conj g).toMonoidHom) := by
  let C := bigK σ n
  have h (v : bigU σ n) : C.relIndex (C.map (MulAut.conj v).toMonoidHom) ≠ 0 := by
    obtain ⟨m, hm⟩ := small_conjugate hdeg hσ v 0
    have hi := congruence_finite_index σ n (tpow_mem k K m) (tpow_ne k K m)
    let e := (MulAut.conj v).toMonoidHom
    have hsub : (congruence σ n (tpow k K m)).map e ≤ C := by
      rintro _ ⟨u, hu, rfl⟩; exact (hm u hu).1
    intro hz
    have h0 := Subgroup.relIndex_eq_zero_of_le_left hsub hz
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj v).injective] at h0
    exact hi.index_ne_zero h0
  refine ⟨⟨h g⟩, ⟨?_⟩⟩
  have he : (C.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = C := by
    rw [Subgroup.map_map, show (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      MonoidHom.id _ by apply MonoidHom.ext; intro x; change g⁻¹*(g*x*g⁻¹)*(g⁻¹)⁻¹=x; group, Subgroup.map_id]
  change (C.map (MulAut.conj g).toMonoidHom).relIndex C ≠ 0
  rw [← Subgroup.relIndex_map_map_of_injective _ _ (f := (MulAut.conj g⁻¹).toMonoidHom)
    (MulAut.conj g⁻¹).injective, he]
  exact h g⁻¹

end SmallConjugates

section CommonSum

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

theorem Flat.at_level (hf : Flat τ ψ f)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hs : SmoothAt k ψ c)
    (g : bigU σ n) :
    ∃ l : ℕ, ∀ m ≥ l, ∀ s x, ∀ u ∈ congruence σ n (tpow k K m),
      f s (x*u*g) = f s (x*g) := by
  obtain ⟨j, _, _, hF⟩ := hf.open_stabilizer ho hdeg hσ hn hscalar hc hc0 hsc hs
  obtain ⟨l, hl⟩ := small_conjugate hdeg hσ g⁻¹ j
  refine ⟨l, ?_⟩
  intro m hm s x u hu
  have hh := hl u ⟨hu.1, hu.2.weaken (tpow_dvd hm)⟩
  rw [inv_inv] at hh
  rw [show x*u*g = x*g*(g⁻¹*u*g) by group, hF _ _ _ hh]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Intertwines.withDen (hM : Intertwines τ w ψ Q M) (hf : Flat τ ψ f)
    (g : bigU σ n) (φ : V →ₗ[ℂ] ℂ) :
    WithDen (Fintype.card k) Q (fun s => φ (M f s g)) := by
  obtain ⟨j, P, h, _⟩ := (hM f hf).2 g φ
  exact WithDen.of_eval (j := j) (P := P) h

theorem Intertwines.at_level (hM : Intertwines τ w ψ Q M) (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (g : bigU σ n) {m : ℕ}
    (h : ∀ s x, ∀ u ∈ congruence σ n (tpow k K m), f s (x*u*g) = f s (x*g)) :
    ∃ R : ℝ, ∀ s : ℂ, R < s.re → ∀ φ : V →ₗ[ℂ] ℂ,
      HasSum (fun i : unip σ n ⧸ rootLevel σ n m =>
        ratio ((bigK σ n).comap (unip σ n).subtype) (rootLevel σ n m) *
          φ (f s (w * (Quotient.out i).val * g))) (φ (M f s g)) := by
  obtain ⟨L, hL, hfi, hF, R, hR⟩ := (hM f hf).1
  let N := unip σ n
  let C := bigK σ n
  let A := C.comap N.subtype
  let B := fiber N L g
  let D := rootLevel σ n m
  have hAB : A.Commensurable B := fiber_commensurable C N L hL hfi g (compact_commensurable hdeg hσ g)
  have hfi' := congruence_finite_index σ n (tpow_mem k K m) (tpow_ne k K m)
  have hAD : A.Commensurable D := by
    have h' : C.Commensurable (congruence σ n (tpow k K m)) :=
      ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩, ⟨hfi'.index_ne_zero⟩⟩
    exact h'.comap N.subtype
  have hBD := hAB.symm.trans hAD
  refine ⟨R, ?_⟩
  intro s hs φ
  let F := fun x : N => φ (f s (w*x.val*g))
  have h₁ (x y : N) (hx : x⁻¹*y ∈ B) : F x = F y :=
    congrArg φ (fiber_congr N L (f s) (hF s) w g x y (QuotientGroup.eq.mpr hx))
  have h₂ (x y : N) (hx : x⁻¹*y ∈ D) : F x = F y := by
    have he := h s (w*x.val) (x.val⁻¹*y.val) hx
    rw [show w * x.val * (x.val⁻¹*y.val) = w * y.val by group] at he
    exact congrArg φ he.symm
  have hb : (B ⊓ D).relIndex B ≠ 0 := by rw [Subgroup.inf_relIndex_left]; exact hBD.2.relIndex_ne_zero
  have hd : (B ⊓ D).relIndex D ≠ 0 := by rw [Subgroup.inf_relIndex_right]; exact hBD.1.relIndex_ne_zero
  apply (quotient_sum_refine hAD inf_le_right hd F h₂ _).mpr
  apply (quotient_sum_refine hAB inf_le_left hb F h₁ _).mp
  obtain ⟨ht, he⟩ := hR s hs g φ
  exact he.symm ▸ ht.hasSum

end CommonSum

section Defect

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

def PointFix (f : ℂ → bigU σ n → V) (g : bigU σ n) (m : ℕ) : Prop :=
  ∀ s x, ∀ u ∈ congruence σ n (tpow k K m), f s (x*u*g) = f s (x*g)

noncomputable def rootWeight (σ : K ≃ₐ[LaurentSeries k] K) (n m : ℕ) : ℂ :=
  ratio ((bigK σ n).comap (unip σ n).subtype) (rootLevel σ n m)

noncomputable def sample (m : ℕ) (w g : bigU σ n) (f : ℂ → bigU σ n → V)
    (s : ℂ) (i : unip σ n ⧸ rootLevel σ n m) : V :=
  rootWeight σ n m • f s (w * (Quotient.out i).val * g)

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem sample_mk {m : ℕ} {g : bigU σ n} (h : PointFix f g m) (s : ℂ) (x : unip σ n) :
    sample m w g f s x = rootWeight σ n m • f s (w * x.val * g) := by
  let y := Quotient.out (x : unip σ n ⧸ rootLevel σ n m)
  have hy : x⁻¹*y ∈ rootLevel σ n m := QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  have he := h s (w*x.val) (x.val⁻¹*y.val) hy
  rw [show w*x.val*(x.val⁻¹*y.val) = w*y.val by group] at he
  exact congrArg (fun v => rootWeight σ n m • v) he

theorem linear_separate {W : Type} [AddCommGroup W] [Module ℂ W] {x y : W}
    (h : ∀ φ : W →ₗ[ℂ] ℂ, φ x = φ y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  rw [map_sub, h, sub_self]

theorem uniform_formula (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q) (hM : Intertwines τ w ψ Q M)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (p : (unip σ n ⧸ rootLevel σ n m) → (unip σ n ⧸ rootLevel σ n m))
      (t : Finset (unip σ n ⧸ rootLevel σ n m)), ∀ s, Q.eval (parameter (Fintype.card k) s) ≠ 0 →
        ∀ f, Flat τ ψ f → ∀ g, PointFix f g m → M f s g =
          annularValue (Fintype.card k) (Fintype.card k ^ (2*(n+1))) (ψ (squareT k K) : ℂ)
            p t (sample m w g f) s := by
  classical
  let q := Fintype.card k
  let d := q ^ (2*(n+1))
  let D := rootLevel σ n m
  let a := (ψ (squareT k K) : ℂ)
  have hq : 1 < q := Fintype.one_lt_card
  have hd0 : 0 < d := by unfold d; exact pow_pos (by omega) _
  obtain ⟨e, he⟩ := dilation σ hn
  have hsub := he.into_level hdeg hσ hn m
  have hi := dilation_index ho hdeg hσ hn m hm e he
  obtain ⟨E, hE⟩ := quotient_contraction D e hsub hi hd0
  let p := fun i => (E i).1
  have hp (x : unip σ n) : p x = (e x : unip σ n ⧸ D) := hE x
  let o := ((1 : unip σ n) : unip σ n ⧸ D)
  have hpo : p o = o := by unfold o; rw [hp, map_one]
  have hreach (i : unip σ n ⧸ D) : ∃ j : ℕ, p^[j] i = o := by
    induction i using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨j, hj⟩ := he.reaches_level hdeg hσ hn m x
      have hit (b : ℕ) : p^[b] (x : unip σ n ⧸ D) = (e^[b] x : unip σ n ⧸ D) := by
        induction b with
        | zero => rfl
        | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hp]
      refine ⟨j, ?_⟩
      unfold o
      rw [hit, QuotientGroup.eq, mul_one]
      exact D.inv_mem hj
  obtain ⟨t, ht⟩ := contraction_exceptions D e hsub hi hd0 (2*m+1)
  refine ⟨p,t,?_⟩
  intro s hs f hf g hg
  let F := sample m w g f
  have htail (z : ℂ) (i) (hi' : i ∉ t) :
      F z i = (a * parameter q z ^ 4 / d) • F z (p i) := by
    induction i using QuotientGroup.induction_on with
    | _ x =>
      unfold F
      rw [hp, sample_mk hg, sample_mk hg, hf.outside_step_at hdeg hσ hn hw hg he z x (mt (ht x) hi')]
      exact smul_comm _ _ _
  apply linear_separate
  intro φ
  have hF (i) : Laurent q (fun z => φ (F z i)) := by
    simp only [F, sample, map_smul, smul_eq_mul]
    exact (Laurent.const _ _).mul (hf.laurent hdeg hσ hn _ φ) hq
  obtain ⟨j, P, hP⟩ := annular_rational hq a p t F φ (d := d) hF hd
  have hA : WithDen q Q (fun z => φ (annularValue q d a p t F z)) :=
    WithDen.of_eval (P := P) (j := j) hP
  obtain ⟨R, hR⟩ := hM.at_level hf hdeg hσ g (m := m) hg
  refine (hM.withDen hf g φ).agree hA hq hQ (max R 0) ?_ s hs
  intro z hz
  have h₁ := hR z ((le_max_left R 0).trans_lt hz) φ
  have h₂ := annular_hasSum hq hd0 ha E (fun _ => rfl) hpo hreach t F z
    ((le_max_right R 0).trans_lt hz) (htail z) φ
  simp only [F, sample, map_smul, smul_eq_mul] at h₂
  exact h₁.unique h₂

/-- A common finite formula at a regular point. The sampling operator is
independent of the section and of the translate as long as the displayed
level fixes the translated section. -/
theorem common_formula (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q) (hM : Intertwines τ w ψ Q M)
    {m : ℕ} (hm : 1 ≤ m) (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ∃ A : ((unip σ n ⧸ rootLevel σ n m) → V) →ₗ[ℂ] V,
      ∀ f, Flat τ ψ f → ∀ g, PointFix f g m → M f s g = A (sample m w g f s) := by
  classical
  let q := Fintype.card k
  let d := q ^ (2*(n+1))
  let D := rootLevel σ n m
  let a := (ψ (squareT k K) : ℂ)
  obtain ⟨p,t,h⟩ := uniform_formula ho hdeg hσ hn hw hQ ha hd hM hm
  let J := fun i : unip σ n ⧸ D => LinearMap.proj (R := ℂ) (φ := fun _ => V) i
  let A := ((factor a).eval (parameter q s))⁻¹ •
    ∑ i ∈ t, (J i - (a * parameter q s ^ 4 / d) • J (p i))
  refine ⟨A, ?_⟩
  intro f hf g hg
  let F := sample m w g f
  have hval : A (sample m w g f s) = annularValue q d a p t F s := by
    simp only [A, J, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, annularValue, F]
  rw [hval]
  exact h s hs f hf g hg

end Defect

section Interpolation

/-- Simultaneous interpolation on every finite set is enough for one
algebraic linear operator. No topology on the vector spaces is used. -/
theorem interpolate_linear {ι X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (x : ι → X) (y : ι → Y)
    (h : ∀ s : Finset ι, ∃ A : X →ₗ[ℂ] Y, ∀ i ∈ s, A (x i) = y i) :
    ∃ A : X →ₗ[ℂ] Y, ∀ i, A (x i) = y i := by
  let F := Finsupp.linearCombination ℂ x
  let G := Finsupp.linearCombination ℂ y
  have hk : LinearMap.ker F.rangeRestrict ≤ LinearMap.ker G := by
    intro c hc
    have h₀ : F c = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
    obtain ⟨A, hA⟩ := h c.support
    apply LinearMap.mem_ker.mpr
    have he : G c = A (F c) := by
      simp only [F, G, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [hA i hi]
    rw [he, h₀, map_zero]
  have hsurj : Function.Surjective F.rangeRestrict := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  let B := LinearMap.liftOfSurjective hsurj ⟨G, hk⟩
  obtain ⟨A, hA⟩ := B.exists_extend
  refine ⟨A, fun i => ?_⟩
  have hh : A (F (Finsupp.single i 1)) = G (Finsupp.single i 1) := by
    change (A.comp (LinearMap.range F).subtype) (F.rangeRestrict _) = _
    rw [hA]
    exact LinearMap.equivOfSurjective_apply _ _
  simpa only [F, G, Finsupp.linearCombination_single, one_smul] using hh

end Interpolation

section Functional

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

theorem Intertwines.functional (hM : Intertwines τ w ψ Q M)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hψ : SmoothAt k ψ c)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ∃ T : (unip σ n → V) →ₗ[ℂ] V, ∀ f, Flat τ ψ f → ∀ g,
      T (fun u => f s (w*u.val*g)) = M f s g := by
  classical
  let I := {f : ℂ → bigU σ n → V // Flat τ ψ f} × bigU σ n
  let X : I → unip σ n → V := fun i u => i.1.val s (w*u.val*i.2)
  let Y : I → V := fun i => M i.1.val s i.2
  have hsamp (i : I) : ∃ l : ℕ, ∀ m ≥ l, PointFix i.1.val i.2 m :=
    i.1.property.at_level ho hdeg hσ hn hscalar hc hc0 hsc hψ i.2
  choose b hb using hsamp
  suffices h : ∃ T : (unip σ n → V) →ₗ[ℂ] V, ∀ i, T (X i) = Y i by
    obtain ⟨T, hT⟩ := h
    exact ⟨T, fun f hf g => hT (⟨f, hf⟩, g)⟩
  apply interpolate_linear
  intro t
  let m := t.sup b + 1
  obtain ⟨A, hA⟩ := common_formula ho hdeg hσ hn hw hQ ha hd hM (m := m) (by omega) s hs
  let L : (unip σ n → V) →ₗ[ℂ] ((unip σ n ⧸ rootLevel σ n m) → V) := {
    toFun := fun F x => rootWeight σ n m • F (Quotient.out x)
    map_add' := by intro x y; funext i; exact smul_add _ _ _
    map_smul' := by intro a x; funext i; exact smul_comm (rootWeight σ n m) a _ }
  refine ⟨A.comp L, fun i hi => ?_⟩
  have him : b i ≤ m := (Finset.le_sup (f := b) hi).trans (Nat.le_succ _)
  exact (hA i.1.val i.1.property i.2 (hb i m him)).symm

end Functional

section Jacobian

variable {G : Type} [Group G] {N C L : Subgroup G}

theorem fiber_iff (N L : Subgroup G) (g : G) (x : N) :
    x ∈ fiber N L g ↔ g⁻¹ * x.val * g ∈ L := by
  constructor
  · rintro ⟨y, hy, he⟩
    change g*y*g⁻¹ = x.val at he
    rw [← he, show g⁻¹ * (g*y*g⁻¹) * g = y by group]
    exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    change g * (g⁻¹*x.val*g) * g⁻¹ = x.val
    group

theorem fiber_compact_eq (N : Subgroup G) {v : G} (hv : v ∈ C) :
    fiber N C v = C.comap N.subtype := by
  ext x
  rw [fiber_iff, Subgroup.mem_comap]
  change v⁻¹*x.val*v ∈ C ↔ x.val ∈ C
  constructor
  · intro h
    have hh := C.mul_mem (C.mul_mem hv h) (C.inv_mem hv)
    rwa [show v * (v⁻¹*x.val*v) * v⁻¹ = x.val by group] at hh
  · exact fun h => C.mul_mem (C.mul_mem (C.inv_mem hv) h) hv

noncomputable def modulus (C N : Subgroup G) (g : G) : ℂ :=
  ratio (C.comap N.subtype) (fiber N C g)

theorem modulus_compact (N : Subgroup G) {v : G} (hv : v ∈ C) : modulus C N v = 1 := by
  rw [modulus, fiber_compact_eq N hv, ratio_self]

theorem fiber_map {v : G} (e : N ≃* N) (he : ∀ x, (e x).val = v*x.val*v⁻¹)
    (L : Subgroup G) (g : G) : (fiber N L g).map e.toMonoidHom = fiber N L (v*g) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [fiber_iff]
    change (v*g)⁻¹ * (e y).val * (v*g) ∈ L
    rw [he, show (v*g)⁻¹ * (v*y.val*v⁻¹) * (v*g) = g⁻¹*y.val*g by group]
    exact (fiber_iff _ _ _ _).mp hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    rw [fiber_iff, h, show (v*g)⁻¹ * (v*(e.symm x).val*v⁻¹) * (v*g) =
      g⁻¹*(e.symm x).val*g by group] at hx
    exact (fiber_iff _ _ _ _).mpr hx

theorem normalizing_equiv {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) :
    ∃ e : N ≃* N, ∀ x, (e x).val = v*x.val*v⁻¹ := by
  have hi := (Subgroup.normalizer (N : Set G)).inv_mem hv
  let e : N ≃* N := {
    toFun := fun x => ⟨_, (Subgroup.mem_normalizer_iff.mp hv x.val).mp x.property⟩
    invFun := fun x => ⟨_, (Subgroup.mem_normalizer_iff.mp hi x.val).mp x.property⟩
    left_inv := by intro x; apply Subtype.ext; dsimp only; group
    right_inv := by intro x; apply Subtype.ext; dsimp only; group
    map_mul' := by intro x y; apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
  exact ⟨e, fun _ => rfl⟩

theorem weight_shift (C N L : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    (hL : L ≤ C) (hi : (L.subgroupOf C).FiniteIndex)
    {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) (g : G) :
    weight C N L (v*g) = modulus C N v * weight C N L g := by
  obtain ⟨e, he⟩ := normalizing_equiv hv
  let A := C.comap N.subtype
  have hv' : A.Commensurable (fiber N C v) := (hcomm v).comap N.subtype
  have hf : A.Commensurable (fiber N L g) := fiber_commensurable C N L hL hi g (hcomm g)
  have hmap : A.map e.toMonoidHom = fiber N C v := by
    have hh := fiber_map e he C 1
    rw [mul_one, fiber_compact_eq _ C.one_mem] at hh
    exact hh
  change ratio A (fiber N L (v*g)) = ratio A (fiber N C v) * ratio A (fiber N L g)
  rw [← fiber_map e he, ← ratio_map A (fiber N L g) e, hmap]
  exact (ratio_trans hv' (by rw [← hmap]; exact hf.map _)).symm

theorem modulus_mul (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) (g : G) :
    modulus C N (v*g) = modulus C N v * modulus C N g := by
  have h : (C.subgroupOf C).FiniteIndex := by rw [Subgroup.subgroupOf_self]; infer_instance
  exact weight_shift C N C hcomm le_rfl h hv g

theorem modulus_ne (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom)) (g : G) :
    modulus C N g ≠ 0 := ratio_ne ((hcomm g).comap N.subtype)

theorem modulus_re_pos (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom)) (g : G) :
    0 < (modulus C N g).re := by
  have h := (hcomm g).comap N.subtype
  have h₁ := h.1.relIndex_ne_zero
  have h₂ := h.2.relIndex_ne_zero
  unfold modulus ratio fiber
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  positivity

end Jacobian

section Modulus

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem normalizer_of_equiv {G : Type} [Group G] {N : Subgroup G} {g : G}
    (e : N ≃* N) (he : ∀ x, (e x).val = g*x.val*g⁻¹) :
    g ∈ Subgroup.normalizer (N : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
  · intro hx
    let y : N := ⟨_, hx⟩
    have h := he (e.symm y)
    rw [e.apply_symm_apply] at h
    change g*x*g⁻¹ = _ at h
    have hy : x = (e.symm y).val := mul_left_cancel (mul_right_cancel h)
    rw [hy]; exact (e.symm y).property

theorem modulus_dilation (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    {m : bigU σ n} {e : unip σ n ≃* unip σ n}
    (hem : ∀ u, (e u).val = m*u.val*m⁻¹) (he : Dilates e) :
    modulus (bigK σ n) (unip σ n) m =
      (((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ))⁻¹ := by
  let A := (bigK σ n).comap (unip σ n).subtype
  let D := rootLevel σ n 1
  let B := D.map e.toMonoidHom
  have hDA : D.Commensurable A := by
    have hfi := congruence_finite_index σ n (tpow_mem k K 1) (tpow_ne k K 1)
    have h : (congruence σ n (tpow k K 1)).Commensurable (bigK σ n) :=
      ⟨⟨hfi.index_ne_zero⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩⟩
    exact h.comap (unip σ n).subtype
  have hmap : A.map e.toMonoidHom = fiber (unip σ n) (bigK σ n) m := by
    have hh := fiber_map e hem (bigK σ n) 1
    rw [mul_one, fiber_compact_eq _ (bigK σ n).one_mem] at hh
    exact hh
  have hA : A.Commensurable (A.map e.toMonoidHom) := by
    rw [hmap]
    exact (compact_commensurable hdeg hσ m).comap (unip σ n).subtype
  have hBD : B ≤ D := he.into_level hdeg hσ hn 1
  have hi : B.relIndex D = Fintype.card k ^ (2*(n+1)) :=
    dilation_index ho hdeg hσ hn 1 le_rfl e he
  have hi0 : B.relIndex D ≠ 0 := hi.trans_ne (by positivity)
  have h₁ := ratio_refine hDA.symm hBD hi0
  have h₂ := ratio_trans hA (hDA.symm.map e.toMonoidHom)
  rw [ratio_map] at h₂
  change ratio A (A.map e.toMonoidHom) * ratio A D = ratio A B at h₂
  change ratio A (fiber (unip σ n) (bigK σ n) m) = _
  rw [← hmap, ← hi]
  have hnz := ratio_ne hDA.symm
  apply mul_right_cancel₀ hnz
  rw [h₂, inv_mul_eq_div, eq_div_iff (Nat.cast_ne_zero.mpr hi0)]
  exact h₁

theorem modulus_unip (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {u : bigU σ n} (hu : u ∈ unip σ n) :
    modulus (bigK σ n) (unip σ n) u = 1 := by
  obtain ⟨m, e, _, hem, he⟩ := dilation_data σ hn
  have hm := normalizer_of_equiv e hem
  have hc := compact_commensurable hdeg hσ (n := n)
  let δ := modulus (bigK σ n) (unip σ n)
  have hstep (x : unip σ n) : δ (e x).val = δ x.val := by
    have hv := Subgroup.le_normalizer (e x).property
    apply mul_right_cancel₀ (modulus_ne _ _ hc m)
    unfold δ
    rw [← modulus_mul _ _ hc hv, hem, inv_mul_cancel_right,
      modulus_mul _ _ hc hm, mul_comm]
  obtain ⟨j, hj⟩ := he.reaches_level hdeg hσ hn 1 ⟨u, hu⟩
  have hit (i : ℕ) : δ (e^[i] ⟨u,hu⟩).val = δ u := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hstep, ih]
  rw [← show δ (e^[j] ⟨u,hu⟩).val = modulus (bigK σ n) (unip σ n) u from hit j]
  exact modulus_compact _ (congruence_le σ n _ hj)

end Modulus

end LocalV2

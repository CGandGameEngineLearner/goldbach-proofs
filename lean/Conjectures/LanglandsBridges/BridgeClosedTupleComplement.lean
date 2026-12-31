import Mathlib

theorem Ctc.dim {k M : Type} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]
    (l : M →ₗ[k] M) (L : Submodule k M) :
    Module.finrank k (L.map l) + Module.finrank k (L ⊓ LinearMap.ker l : Submodule k M) =
      Module.finrank k L := by
  have h := (l.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  have h2 : LinearMap.ker (l.domRestrict L) = (LinearMap.ker l).comap L.subtype := rfl
  rw [h2, (Submodule.equivSubtypeMap L ((LinearMap.ker l).comap L.subtype)).finrank_eq,
    Submodule.map_comap_subtype] at h
  exact h

theorem Ctc.lift {k M ι : Type} [Field k] [Ring M] [Algebra k M] [Module.Finite k M]
    (p q : M) (A B : ι → M) (g : Mˣ) (hpq : p + q = 1) (hpp : p * p = p)
    (hA : ∀ i, q * A i * p = 0) (hB : ∀ i, B i = p * A i * p + q * A i * q)
    (hg : ∀ i, (g : M) * A i = B i * g) :
    ∃ X : M, X * p = 0 ∧ (∀ i, A i * X = X * B i) ∧ q * X = q := by
  have hq : q = 1 - p := by rw [← hpq]; abel
  have hqp : q * p = 0 := by rw [hq, sub_mul, one_mul, hpp, sub_self]
  have hpq0 : p * q = 0 := by rw [hq, mul_sub, mul_one, hpp, sub_self]
  have hqq : q * q = q := by nth_rw 2 [hq]; rw [mul_sub, mul_one, hqp, sub_zero]
  have hqB : ∀ i, q * B i = q * A i := by
    intro i
    have : q * A i = q * A i * p + q * A i * q := by rw [← mul_add, hpq, mul_one]
    rw [this, hA, hB, mul_add, ← mul_assoc, ← mul_assoc, hqp, ← mul_assoc, ← mul_assoc, hqq]
    simp
  have hBq : ∀ i, B i * q = q * B i := by
    intro i
    rw [hB, mul_add]
    simp only [add_mul, mul_assoc, hpq0, hqq]
    simp only [← mul_assoc, hqp, hqq]
    simp
  have hAp : ∀ i, A i * p = B i * p := by
    intro i
    have : A i * p = p * A i * p + q * A i * p := by rw [← add_mul, ← add_mul, hpq, one_mul]
    rw [this, hA, hB, add_mul]
    simp only [mul_assoc, hpp, hqp]
    simp
  let N : Submodule k M := LinearMap.ker (LinearMap.mulRight k p) ⊓
    ⨅ i, LinearMap.ker (LinearMap.mulLeft k (B i) - LinearMap.mulRight k (B i))
  let L : Submodule k M := LinearMap.ker (LinearMap.mulRight k p) ⊓
    ⨅ i, LinearMap.ker (LinearMap.mulLeft k (A i) - LinearMap.mulRight k (B i))
  have hN : ∀ X, X ∈ N ↔ X * p = 0 ∧ ∀ i, B i * X = X * B i := by
    intro X
    simp [N, Submodule.mem_iInf, sub_eq_zero]
  have hL : ∀ X, X ∈ L ↔ X * p = 0 ∧ ∀ i, A i * X = X * B i := by
    intro X
    simp [L, Submodule.mem_iInf, sub_eq_zero]
  let l := LinearMap.mulLeft k q
  have hker : L ⊓ LinearMap.ker l = N ⊓ LinearMap.ker l := by
    ext X
    simp only [Submodule.mem_inf, hN, hL, LinearMap.mem_ker, l, LinearMap.mulLeft_apply]
    refine and_congr_left fun h => and_congr_right fun _ => forall_congr' fun i => ?_
    have hX : X = p * X := by
      have : X = p * X + q * X := by rw [← add_mul, hpq, one_mul]
      rw [h] at this
      simpa using this
    have : A i * X = B i * X := by rw [hX, ← mul_assoc, ← mul_assoc, hAp]
    rw [this]
  have hle : L.map l ≤ N.map l := by
    rintro _ ⟨X, hX, rfl⟩
    have hX := (hL X).1 hX
    refine ⟨q * X, (hN _).2 ⟨by rw [mul_assoc, hX.1, mul_zero], fun i => ?_⟩, ?_⟩
    · rw [← mul_assoc, hBq, hqB, mul_assoc, hX.2, mul_assoc]
    · simp only [l, LinearMap.mulLeft_apply]
      rw [← mul_assoc, hqq]
  have hNL : Module.finrank k N ≤ Module.finrank k L := by
    have hinj : Function.Injective (LinearMap.mulLeft k (↑g⁻¹ : M)) := by
      intro a b h
      simpa using h
    rw [(Submodule.equivMapOfInjective _ hinj N).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨X, hX, rfl⟩
    have hX := (hN X).1 hX
    have hg' : ∀ i, A i * (↑g⁻¹ : M) = ↑g⁻¹ * B i := by
      intro i
      rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← hg, Units.inv_mul_cancel_left]
    refine (hL _).2 ⟨?_, fun i => ?_⟩
    · rw [LinearMap.mulLeft_apply, mul_assoc, hX.1, mul_zero]
    · rw [LinearMap.mulLeft_apply, ← mul_assoc, hg', mul_assoc, hX.2, mul_assoc]
  have h1 := Ctc.dim l L
  have h2 := Ctc.dim l N
  rw [hker] at h1
  have h3 : L.map l = N.map l :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have h4 : q ∈ N.map l := ⟨q, (hN q).2 ⟨hqp, hBq⟩, hqq⟩
  rw [← h3] at h4
  obtain ⟨X, hX, hX2⟩ := h4
  exact ⟨X, ((hL X).1 hX).1, ((hL X).1 hX).2, hX2⟩

theorem Ctc.limit {k σ : Type} [Field k] [Infinite k] (b d : σ → k) (f : MvPolynomial σ k)
    (h : ∀ t : k, t ≠ 0 → MvPolynomial.eval (fun s => b s + t * d s) f = 0) :
    MvPolynomial.eval b f = 0 := by
  let F : Polynomial k := MvPolynomial.eval₂ Polynomial.C
    (fun s => Polynomial.C (b s) + Polynomial.X * Polynomial.C (d s)) f
  have hF : ∀ t, F.eval t = MvPolynomial.eval (fun s => b s + t * d s) f := by
    intro t
    have := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun s => Polynomial.C (b s) + Polynomial.X * Polynomial.C (d s)) f
    rw [Polynomial.coe_evalRingHom] at this
    change Polynomial.eval t F = _ at this
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext; simp
    · funext s
      simp
      ring
  have h0 : Polynomial.X * F = 0 := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp [hF, h t ht]
  have h1 : F = 0 := (mul_eq_zero.1 h0).resolve_left Polynomial.X_ne_zero
  have h2 := hF 0
  rw [h1] at h2
  simpa using h2.symm


theorem Conjectures.LanglandsBridges.BridgeClosedTupleComplement : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    (∀ B : Fin m → M, (∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev B f = 0) →
      ∃ g : Mˣ, conj g = B) →
    let stable := fun W : Submodule k (Fin n → k) =>
      ∀ i, ∀ x ∈ W, Matrix.mulVec (A i) x ∈ W
    ∀ W, stable W → ∃ U, stable U ∧ IsCompl W U) := by
  intro k _ _ _ n m M A conj ev hcl stable W hW
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin n) (Fin n) k, ∀ v, p.mulVec v = (π v : Fin n → k) :=
    ⟨LinearMap.toMatrix' (W.subtype ∘ₗ π), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl⟩
  have hpW : ∀ v, p.mulVec v ∈ W := fun v => by rw [hp]; exact (π v).2
  have hpid : ∀ v ∈ W, p.mulVec v = v := fun v hv => by
    rw [hp]
    exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨v, hv⟩)
  have hext : ∀ C D : Matrix (Fin n) (Fin n) k, (∀ v, C.mulVec v = D.mulVec v) → C = D := by
    intro C D h
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h]
  obtain ⟨q, hq⟩ : ∃ q : Matrix (Fin n) (Fin n) k, p + q = 1 := ⟨1 - p, by abel⟩
  have hq' : q = 1 - p := by rw [← hq]; abel
  have hpp : p * p = p := hext _ _ fun v => by
    rw [← Matrix.mulVec_mulVec, hpid _ (hpW v)]
  have hqp : q * p = 0 := by rw [hq', sub_mul, one_mul, hpp, sub_self]
  have hpq : p * q = 0 := by rw [hq', mul_sub, mul_one, hpp, sub_self]
  have hqq : q * q = q := by nth_rw 2 [hq']; rw [mul_sub, mul_one, hqp, sub_zero]
  have hpA : ∀ i, p * (A i * p) = A i * p := fun i => hext _ _ fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hpid _ (hW i _ (hpW v))]
  have hA0 : ∀ i, q * A i * p = 0 := fun i => by
    rw [hq', mul_assoc, sub_mul, one_mul, hpA, sub_self]
  obtain ⟨g, hg⟩ := hcl (fun i => p * A i * p + q * A i * q) (by
    intro f hf
    refine Ctc.limit _ (fun t => (p * A t.1 * q) t.2.1 t.2.2) f (fun t ht => ?_)
    have h1 : (t • p + q) * (t⁻¹ • p + q) = 1 := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul, hpp,
        smul_mul_assoc, hpq, mul_smul_comm, hqp, hqq, smul_zero, smul_zero, ← hq]
      abel
    have h2 : (t⁻¹ • p + q) * (t • p + q) = 1 := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, inv_mul_cancel₀ ht, one_smul, hpp,
        smul_mul_assoc, hpq, mul_smul_comm, hqp, hqq, smul_zero, smul_zero, ← hq]
      abel
    have h3 := hf ⟨t • p + q, t⁻¹ • p + q, h1, h2⟩
    have h4 : ∀ i, (t • p + q) * A i * (t⁻¹ • p + q) =
        (p * A i * p + q * A i * q) + t • (p * A i * q) := by
      intro i
      have e1 : (t • p) * A i * (t⁻¹ • p) = p * A i * p := by
        rw [smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul]
      have e2 : q * A i * (t⁻¹ • p) = 0 := by rw [mul_smul_comm, hA0, smul_zero]
      rw [add_mul, add_mul, mul_add, mul_add, e1, e2, smul_mul_assoc, smul_mul_assoc]
      abel
    refine Eq.trans ?_ h3
    change MvPolynomial.eval _ f = MvPolynomial.eval _ f
    congr 2
    funext s
    have := congrFun (congrFun (h4 s.1) s.2.1) s.2.2
    exact this.symm)
  obtain ⟨X, hXp, hXA, hqX⟩ := Ctc.lift (k := k) p q A
    (fun i => p * A i * p + q * A i * q) g hq hpp hA0 (fun _ => rfl) (fun i => by
      have := congrFun hg i
      change (g : Matrix (Fin n) (Fin n) k) * A i * (↑(g⁻¹) : Matrix (Fin n) (Fin n) k) = _ at this
      rw [← this, Units.inv_mul_cancel_right])
  have hqW : ∀ v, q.mulVec v = 0 → v ∈ W := by
    intro v hv
    rw [hq', Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    rw [hv]
    exact hpW v
  have hWq : ∀ v ∈ W, q.mulVec v = 0 := by
    intro v hv
    rw [hq', Matrix.sub_mulVec, Matrix.one_mulVec, hpid v hv, sub_self]
  have hXq : X * q = X := by rw [hq', mul_sub, mul_one, hXp, sub_zero]
  refine ⟨LinearMap.range (Matrix.toLin' X), ?_, ?_⟩
  · rintro i _ ⟨v, rfl⟩
    refine ⟨(p * A i * p + q * A i * q).mulVec v, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXA]
  · constructor
    · rw [Submodule.disjoint_def]
      rintro _ hw ⟨v, rfl⟩
      rw [Matrix.toLin'_apply] at hw ⊢
      have h1 := hWq _ hw
      rw [Matrix.mulVec_mulVec, hqX] at h1
      rw [← hXq, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      refine Submodule.mem_sup.2 ⟨v - X.mulVec v, hqW _ ?_, X.mulVec v, ⟨v, ?_⟩, by abel⟩
      · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hqX, sub_self]
      · rw [Matrix.toLin'_apply]

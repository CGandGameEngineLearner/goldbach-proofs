-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryCellB.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 0e2b522eb54027c9e7cc782efa453a2f7a7f2ec9a73a4227ca64036c513a4286.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryCell

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Helper: compose two bi-polynomial coordinate substitutions `ev (ev x Q) P = ev x (bind₁ Q P)`. -/
lemma eval_bind1_eq {K σ τ : Type} [Field K]
    (Q : τ → MvPolynomial σ K) (P : MvPolynomial τ K) (x : σ → K) :
    eval x (eval₂ C Q P) = eval (fun j => eval x (Q j)) P := by
  have h := MvPolynomial.hom_eval₂ P C (eval x) Q
  rwa [show (eval x).comp C = RingHom.id K from RingHom.ext fun r => by simp] at h

/-- Conjugate a bi-polynomial isomorphism `φ : G₁ ≃* G₂` by `a₁ ∈ GL_n(E)` on source and
`a₂ ∈ GL_m(E)` on target: `x ↦ a₂⁻¹ * φ (a₁ * x * a₁⁻¹) * a₂`. -/
lemma conj_bipoly_equiv {E : Type} [Field E] {n m : ℕ}
    {P G₁ : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}
    {G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ}
    (a₁ : (Matrix (Fin n) (Fin n) E)ˣ) (a₂ : (Matrix (Fin m) (Fin m) E)ˣ)
    (hP : P = G₁.map (MulAut.conj a₁).toMonoidHom)
    (hG₂ : G₂'' = G₂'.map (MulAut.conj a₂⁻¹).toMonoidHom)
    (φ : P ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hφ_f : ∀ x : P, ∀ i, matPt (φ x).val i = eval (matPt x.val) (f_E i))
    (hφ_h : ∀ y : G₂', ∀ i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i)) :
    ∃ (φ₂ : G₁ ≃* G₂'')
      (f₂ : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
      (h₂ : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E),
      (∀ x : G₁, (φ₂ x).val = a₂⁻¹ * (φ ⟨a₁ * x.val * a₁⁻¹, by rw [hP]; exact ⟨x.val, x.2, rfl⟩⟩).val * a₂) ∧
      (∀ x : G₁, ∀ i, matPt (φ₂ x).val i = eval (matPt x.val) (f₂ i)) ∧
      (∀ y : G₂'', ∀ i, matPt (φ₂.symm y).val i = eval (matPt y.val) (h₂ i)) := by
  let e₁ : G₁ ≃* P := (MulEquiv.subgroupMap (MulAut.conj a₁) G₁).trans (MulEquiv.subgroupCongr hP.symm)
  let e₂ : G₂' ≃* G₂'' := (MulEquiv.subgroupMap (MulAut.conj a₂⁻¹) G₂').trans (MulEquiv.subgroupCongr hG₂.symm)
  let φ₂ : G₁ ≃* G₂'' := (e₁.trans φ).trans e₂
  let f₂ : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E := fun i =>
    eval₂ C (matConjPoly a₁) (eval₂ C f_E (matConjPoly a₂⁻¹ i))
  let h₂ : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E := fun i =>
    eval₂ C (matConjPoly a₂) (eval₂ C h_E (matConjPoly a₁⁻¹ i))
  have hmc : ∀ {s : ℕ} (g x : (Matrix (Fin s) (Fin s) E)ˣ) (i : Bool × Fin s × Fin s),
      eval (matPt x) (matConjPoly g i) = matPt (g * x * g⁻¹) i := fun g x i => by
    have h := eval₂_matConjPoly (RingHom.id E) g x i
    simpa [eval₂_id] using h
  refine ⟨φ₂, f₂, h₂, fun x => by change a₂⁻¹ * (φ (e₁ x)).val * a₂⁻¹⁻¹ = _; rw [inv_inv]; rfl, ?_, ?_⟩
  · intro x i
    change matPt (a₂⁻¹ * (φ (e₁ x)).val * a₂⁻¹⁻¹) i = _
    rw [← hmc a₂⁻¹ (φ (e₁ x)).val i]
    dsimp only [f₂]
    rw [eval_bind1_eq, eval_bind1_eq]
    have h1 : (fun j => eval (matPt x.val) (matConjPoly a₁ j)) = matPt (e₁ x).val :=
      funext fun j => hmc a₁ x.val j
    rw [h1]
    have h2 : (fun j => eval (matPt (e₁ x).val) (f_E j)) = matPt (φ (e₁ x)).val :=
      funext fun j => (hφ_f (e₁ x) j).symm
    rw [h2]
  · intro y i
    change matPt (a₁⁻¹ * (φ.symm (e₂.symm y)).val * a₁⁻¹⁻¹) i = _
    rw [← hmc a₁⁻¹ (φ.symm (e₂.symm y)).val i]
    dsimp only [h₂]
    rw [eval_bind1_eq, eval_bind1_eq]
    have h1 : (fun j => eval (matPt y.val) (matConjPoly a₂ j)) = matPt (e₂.symm y).val :=
      funext fun j => by
        have hy : (e₂.symm y).val = a₂ * y.val * a₂⁻¹ := by
          change a₂⁻¹⁻¹ * y.val * a₂⁻¹ = _; rw [inv_inv]
        rw [hy]; exact hmc a₂ y.val j
    rw [h1]
    have h2 : (fun j => eval (matPt (e₂.symm y).val) (h_E j)) = matPt (φ.symm (e₂.symm y)).val :=
      funext fun j => (hφ_h (e₂.symm y) j).symm
    rw [h2]

/-- Align the split torus and root datum of `G₁` and `G₁E` with `(w₂, R₂_pairs)` via
`TorusConj.conj_torus_of_bipoly`, `model_reindex`, and `same_root_datum_of_bipoly`. -/
lemma align_G1_with_G2 {E : Type} [Field E] [IsAlgClosed E]
    {K₀ : Type} [Field K₀] [IsAlgClosed K₀] {n m r r₂ : ℕ}
    (ι_E : K₀ →+* E) (b₁ : (Matrix (Fin n) (Fin n) K₀)ˣ) (a₂ : (Matrix (Fin m) (Fin m) E)ˣ)
    (G₁ : Subgroup (Matrix (Fin n) (Fin n) K₀)ˣ)
    (G₁E P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hP_eq : P = G₁E.map (MulAut.conj (um ι_E b₁)).toMonoidHom)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj a₂⁻¹).toMonoidHom)
    (w₁ : Fin n → Fin r → ℤ) (R₀ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hM_G₁ : SatakeData.model G₁ w₁ R₀) (hM_G₁E : SatakeData.model G₁E w₁ R₀)
    (hR₂_data : RootS.Data R₂_pairs) (hM_G₂'' : PinBundle.Model G₂'' w₂ R₂_pairs)
    (φ : P ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hφ_f : ∀ x : P, ∀ i, matPt (φ x).val i = eval (matPt x.val) (f_E i))
    (hφ_h : ∀ y : G₂', ∀ i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i)) :
    ∃ (w₁' : Fin n → Fin r₂ → ℤ),
      PinBundle.Model G₁ w₁' R₂_pairs ∧
      PinBundle.Model G₁E w₁' R₂_pairs := by
  obtain ⟨φ₂, f₂, h₂, -, hf₂, hh₂⟩ := conj_bipoly_equiv (um ι_E b₁) a₂ hP_eq hG₂''_eq φ f_E h_E hφ_f hφ_h
  obtain ⟨z, hz, hr, M, N, hMN, hNM, hT⟩ :=
    conj_torus_of_bipoly G₁E G₂'' w₁ R₀ w₂ R₂_pairs hM_G₁E hM_G₂'' φ₂ f₂ h₂ hf₂ hh₂
  subst hr
  have hG₂_fix : G₂'' = G₂''.map (MulAut.conj z⁻¹⁻¹).toMonoidHom := by
    ext y; constructor
    · intro hy; refine ⟨z⁻¹ * y * z, G₂''.mul_mem (G₂''.mul_mem (G₂''.inv_mem hz) hy) hz, ?_⟩
      change z⁻¹⁻¹ * (z⁻¹ * y * z) * z⁻¹⁻¹⁻¹ = y; group
    · rintro ⟨x, hx, rfl⟩
      change z⁻¹⁻¹ * x * z⁻¹⁻¹⁻¹ ∈ G₂''
      rw [inv_inv]; exact G₂''.mul_mem (G₂''.mul_mem hz hx) (G₂''.inv_mem hz)
  obtain ⟨φ₃, f₃, h₃, hφ₃_val, hf₃, hh₃⟩ := conj_bipoly_equiv 1 z⁻¹ (by
    ext x; constructor
    · intro hx; exact ⟨x, hx, by change 1 * x * 1⁻¹ = x; group⟩
    · rintro ⟨y, hy, rfl⟩; change 1 * y * 1⁻¹ ∈ G₁E; simpa using hy) hG₂_fix φ₂ f₂ h₂ hf₂ hh₂
  obtain ⟨hD₀', hM_G₁'⟩ := model_reindex G₁ w₁ R₀ hM_G₁ M N hMN hNM
  obtain ⟨_, hM_G₁E'⟩ := model_reindex G₁E w₁ R₀ hM_G₁E M N hMN hNM
  let w₁' : Fin n → Fin r → ℤ := fun i a => ∑ b : Fin r, w₁ i b * M b a
  let R₀' : Finset ((Fin r → ℤ) × (Fin r → ℤ)) :=
    R₀.image fun p => (fun a => ∑ b : Fin r, M b a * p.1 b, fun a => ∑ b : Fin r, N a b * p.2 b)
  have hR_eq : R₀' = R₂_pairs :=
    same_root_datum_of_bipoly G₁E G₂'' w₁' R₀' w₂ R₂_pairs hD₀' hR₂_data hM_G₁E' hM_G₂'' φ₃ f₃ h₃ hf₃ hh₃
      (fun s g hg => by
        obtain ⟨g₁, hg₁, hg₁_eq⟩ := hT s
        have hgg : g = g₁ := Subtype.ext (hg.trans hg₁.symm)
        subst hgg
        rw [hφ₃_val g]; simpa using hg₁_eq)
  change PinBundle.Model G₁ w₁' R₀' at hM_G₁'
  change PinBundle.Model G₁E w₁' R₀' at hM_G₁E'
  rw [hR_eq] at hM_G₁' hM_G₁E'
  exact ⟨w₁', hM_G₁', hM_G₁E'⟩

/-- Lift `J₂_OL₁`, `fiber'`, `g_OL₁`, and `D_kd₁` from `d₁` to any multiple `d₂` (`d₁ ∣ d₂`),
proving `vanIdeal G₂'' = map inclL₂ J₂_OL₂`, `map red₂ J₂_OL₂ = fiber'`, torsion-freeness, and
unit equations containment so `RootSubgroupLift.lift_root_pair_OL` applies directly over `OL₂`. -/
lemma lift_J2_OL1_to_OL2
    {p t m d₁ d₂ c : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₁₂ : d₁ ∣ d₂)
    {E Γ₀ k : Type} [Field E] [CharP E p] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [Field k]
    {H : Type} [Monoid H]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D L₁ L₂ : Subfield E) (hD_L1 : D ≤ L₁) (hL1_L2 : L₁ ≤ L₂)
    (hL₁_eq : L₁ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
    (hL₂_eq : L₂ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₂) = x}))
    (red_OE : OE →+* k)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    (u_c₁ : (Matrix (Fin m) (Fin m) (OE.comap L₁.subtype))ˣ)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (um (L₁.subtype.comp (OE.comap L₁.subtype).subtype) u_c₁)⁻¹).toMonoidHom)
    {ι_b₂ : Type} [Fintype ι_b₂] (b₂ : ι_b₂ → OE.comap L₂.subtype)
    (hcoord₂ : ∀ x : L₂, ∃ cc : ι_b₂ → D,
      x.val = ∑ i : ι_b₂, D.subtype (cc i) * (b₂ i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b₂, D.subtype (cc i) ∈ OE))
    (hli₂ : ∀ cc : ι_b₂ → D, ∑ i : ι_b₂, D.subtype (cc i) * (b₂ i).val.val = 0 → ∀ i, cc i = 0)
    (πL₂ : OE.comap L₂.subtype) (hπL₂_ne : πL₂.val.val ≠ 0)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL₁ : Fin c → MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype))
    (D_kd₁ : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁)))
    (ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OE.comap L₁.subtype)
    (hι_kd₁_val : ∀ z : finSubfieldA E p (t * d₁), (ι_kd₁_OL₁ z).val.val = z.1)
    (ι_kd₂_OL₂ : finSubfieldA E p (t * d₂) →+* OE.comap L₂.subtype)
    (hι_kd₂_val : ∀ z : finSubfieldA E p (t * d₂), (ι_kd₂_OL₂ z).val.val = z.1)
    (ι_kd1_2 : finSubfieldA E p (t * d₁) →+* finSubfieldA E p (t * d₂))
    (hι_kd12_val : ∀ z : finSubfieldA E p (t * d₁), (ι_kd1_2 z).1 = z.1)
    (J₂_OL₁ : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype)))
    (hJ₂_OL₁_iff : ∀ f, f ∈ J₂_OL₁ ↔ ∀ g ∈ G₂'', eval₂ (L₁.subtype.comp (OE.comap L₁.subtype).subtype) (matPt g) f = 0)
    (J₂_OL₂ : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₂.subtype)))
    (hJ₂_OL₂_iff : ∀ f, f ∈ J₂_OL₂ ↔ ∀ g ∈ G₂'', eval₂ (L₂.subtype.comp (OE.comap L₂.subtype).subtype) (matPt g) f = 0)
    (hvan_G₂'' : vanIdeal G₂'' = Ideal.map (MvPolynomial.map (L₁.subtype.comp (OE.comap L₁.subtype).subtype)) J₂_OL₁)
    (hg_mem₁ : ∀ i, g_OL₁ i ∈ J₂_OL₁)
    (hD_span₁ : ∀ h ∈ Ideal.map (MvPolynomial.map (redSub OE red_OE L₁)) J₂_OL₁,
      ∃ M : ℕ, (MvPolynomial.map ((redSub OE red_OE L₁).comp ι_kd₁_OL₁) D_kd₁) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map (redSub OE red_OE L₁) (g_OL₁ i)))
    (hD_one₁ : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (MvPolynomial.map ((redSub OE red_OE L₁).comp ι_kd₁_OL₁) D_kd₁) ≠ 0)
    (hjac_one₁ : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map (redSub OE red_OE L₁) (g_OL₁ i))).det ≠ 0) :
    let OL₁ := OE.comap L₁.subtype
    let OL₂ := OE.comap L₂.subtype
    let inclL₁ := L₁.subtype.comp OL₁.subtype
    let inclL₂ := L₂.subtype.comp OL₂.subtype
    let ι_1_2 : OL₁ →+* OL₂ := ((Subfield.inclusion hL1_L2).comp OL₁.subtype).codRestrict OL₂ (fun x => x.2)
    let red₁ := redSub OE red_OE L₁
    let red₂ := redSub OE red_OE L₂
    let g_OL₂ : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL₂ := fun i => MvPolynomial.map ι_1_2 (g_OL₁ i)
    let D_kd₂ : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₂)) := MvPolynomial.map ι_kd1_2 D_kd₁
    vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₂) J₂_OL₂ ∧
    Ideal.map (MvPolynomial.map red₂) J₂_OL₂ = Ideal.map (MvPolynomial.map red₁) J₂_OL₁ ∧
    (∀ f, C πL₂ * f ∈ J₂_OL₂ → f ∈ J₂_OL₂) ∧
    (∀ q ∈ unitEqs OL₂ m, q ∈ J₂_OL₂) ∧
    (∀ i, g_OL₂ i ∈ J₂_OL₂) ∧
    (∀ h ∈ Ideal.map (MvPolynomial.map red₁) J₂_OL₁, ∃ M : ℕ,
      (MvPolynomial.map (red₂.comp ι_kd₂_OL₂) D_kd₂) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red₂ (g_OL₂ i))) ∧
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₂.comp ι_kd₂_OL₂) D_kd₂) ≠ 0 ∧
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₂ (g_OL₂ i))).det ≠ 0 := by
  intro OL₁ OL₂ inclL₁ inclL₂ ι_1_2 red₁ red₂ g_OL₂ D_kd₂
  have hcomp_incl : inclL₂.comp ι_1_2 = inclL₁ := RingHom.ext fun _ => rfl
  have hcomp_red : red₂.comp ι_1_2 = red₁ := RingHom.ext fun _ => rfl
  have hJ₂_E : vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₂) J₂_OL₂ := by
    apply le_antisymm
    · rw [hvan_G₂'']
      refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
      change MvPolynomial.map inclL₁ q ∈ Ideal.map (MvPolynomial.map inclL₂) J₂_OL₂
      rw [show MvPolynomial.map inclL₁ q = MvPolynomial.map inclL₂ (MvPolynomial.map ι_1_2 q) by
        rw [MvPolynomial.map_map, hcomp_incl]]
      exact Ideal.mem_map_of_mem _ ((hJ₂_OL₂_iff _).mpr fun g hg => by rw [eval₂_map, hcomp_incl]; exact (hJ₂_OL₁_iff q).mp hq g hg)
    · refine Ideal.map_le_iff_le_comap.mpr fun q hq g hg => ?_
      change eval (matPt g) (MvPolynomial.map inclL₂ q) = 0
      rw [eval_map]; exact (hJ₂_OL₂_iff q).mp hq g hg
  have hfiber₂_eq : Ideal.map (MvPolynomial.map red₂) J₂_OL₂ = Ideal.map (MvPolynomial.map red₁) J₂_OL₁ := by
    let O := OE.comap D.subtype
    let j₁ : O →+* OL₁ := ((Subfield.inclusion hD_L1).comp O.subtype).codRestrict OL₁ (fun x => x.2)
    let j₂ : O →+* OL₂ := ((Subfield.inclusion (le_trans hD_L1 hL1_L2)).comp O.subtype).codRestrict OL₂ (fun x => x.2)
    let u_c₂ : (Matrix (Fin m) (Fin m) OL₂)ˣ := um ι_1_2 u_c₁
    let u_c_E : (Matrix (Fin m) (Fin m) E)ˣ := um inclL₁ u_c₁
    have hD_L2 : D ≤ L₂ := le_trans hD_L1 hL1_L2
    have hι_j : j₂ = ι_1_2.comp j₁ := RingHom.ext fun _ => Subtype.ext (Subtype.ext rfl)
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
      have hvan_f : ∀ x : H,
          eval₂ (L₂.subtype.comp OL₂.subtype) (fun z => L₂.subtype (Subfield.inclusion hD_L2 (matPt (ρ x) z)))
            (conjPoly u_c₂⁻¹ f) = 0 := fun x => by
        have hpt0 : (fun z => L₂.subtype (Subfield.inclusion hD_L2 (matPt (ρ x) z))) =
            matPt (um D.subtype (ρ x)) := by funext ⟨bl, i, j⟩; cases bl <;> rfl
        change eval₂ inclL₂ _ (conjPoly u_c₂⁻¹ f) = 0
        rw [hpt0, eval₂_conjPoly]
        have hx_G₂ : um D.subtype (ρ x) ∈ G₂' := (hG₂_cut _).mpr fun w hw => by
          have h := (hJ_iff w).mp hw x
          have hhom := MvPolynomial.hom_eval₂ w O.subtype D.subtype (matPt (ρ x))
          rw [h, map_zero] at hhom
          have hpt : matPt (um D.subtype (ρ x)) = fun z => D.subtype (matPt (ρ x) z) := by
            funext ⟨bl, i, j⟩; cases bl <;> rfl
          exact (congrArg (fun fn => eval₂ (D.subtype.comp O.subtype) fn w) hpt).trans hhom.symm
        have hmem'' : u_c_E⁻¹ * um D.subtype (ρ x) * u_c_E ∈ G₂'' := by
          rw [hG₂''_eq]; exact ⟨_, hx_G₂, rfl⟩
        have hu_eq : ICv.mp inclL₂ u_c₂⁻¹ = u_c_E⁻¹ := by
          change um inclL₂ (um ι_1_2 u_c₁)⁻¹ = (um inclL₁ u_c₁)⁻¹
          rw [um_inv, um_comp, show inclL₂.comp ι_1_2 = inclL₁ from hcomp_incl]
        have h1 := (hJ₂_OL₂_iff f).mp hf _ hmem''
        rwa [hu_eq, inv_inv]
      have hf'_mem : conjPoly u_c₂⁻¹ f ∈ Ideal.map (MvPolynomial.map j₂) J :=
        mem_map_J_of_vanish_OL (Subfield.inclusion hD_L2)
          L₂.subtype L₂.subtype_injective OE O.toSubring (fun _ => Iff.rfl) OL₂.toSubring (fun _ => Iff.rfl)
          j₂ (fun _ => rfl) b₂ hcoord₂ hli₂ (fun x => matPt (ρ x)) J hJ_iff (conjPoly u_c₂⁻¹ f) hvan_f
      have hf_eq : f = conjPoly u_c₂ (conjPoly u_c₂⁻¹ f) := by
        rw [conjPoly_comp, inv_mul_cancel, conjPoly_one]
      have hf_mem : f ∈ Ideal.map (MvPolynomial.map ι_1_2) J₂_OL₁ := by
        rw [hf_eq]
        refine Submodule.span_induction
          (p := fun a _ => conjPoly u_c₂ a ∈ Ideal.map (MvPolynomial.map ι_1_2) J₂_OL₁)
          ?_ (by simp [conjPoly])
          (fun a b _ _ ha hb => by
            rw [show conjPoly u_c₂ (a + b) = conjPoly u_c₂ a + conjPoly u_c₂ b from map_add (bind₁ _) _ _]
            exact Ideal.add_mem _ ha hb)
          (fun s a _ ha => by
            rw [smul_eq_mul, show conjPoly u_c₂ (s * a) = conjPoly u_c₂ s * conjPoly u_c₂ a from map_mul (bind₁ _) _ _]
            exact Ideal.mul_mem_left _ _ ha) hf'_mem
        rintro _ ⟨w, hw, rfl⟩
        have hrew : conjPoly u_c₂ (MvPolynomial.map j₂ w) =
            MvPolynomial.map ι_1_2 (conjPoly u_c₁ (MvPolynomial.map j₁ w)) := by
          rw [hι_j, ← MvPolynomial.map_map, show u_c₂ = Units.map ι_1_2.mapMatrix.toMonoidHom u_c₁ from rfl,
            map_conjPoly_eq]
        rw [hrew]
        refine Ideal.mem_map_of_mem _ ((hJ₂_OL₁_iff _).mpr fun g hg => ?_)
        change eval₂ inclL₁ (matPt g) (conjPoly u_c₁ (MvPolynomial.map j₁ w)) = 0
        rw [eval₂_conjPoly, eval₂_map]
        rw [hG₂''_eq] at hg; obtain ⟨y, hy, rfl⟩ := hg
        have hmid : ICv.mp inclL₁ u_c₁ * ((MulAut.conj (um inclL₁ u_c₁)⁻¹).toMonoidHom y) * (ICv.mp inclL₁ u_c₁)⁻¹ = y := by
          change u_c_E * (u_c_E⁻¹ * y * u_c_E⁻¹⁻¹) * u_c_E⁻¹ = y; group
        rw [hmid]; exact (hG₂_cut y).mp hy w hw
      refine Submodule.span_induction
        (p := fun a _ => MvPolynomial.map red₂ a ∈ Ideal.map (MvPolynomial.map red₁) J₂_OL₁)
        ?_ (by rw [map_zero]; exact Ideal.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun r a _ ha => by
          change MvPolynomial.map red₂ (r * a) ∈ _; rw [map_mul]; exact Ideal.mul_mem_left _ _ ha) hf_mem
      rintro _ ⟨w, hw, rfl⟩
      rw [MvPolynomial.map_map, hcomp_red]; exact Ideal.mem_map_of_mem _ hw
    · refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
      change MvPolynomial.map red₁ q ∈ Ideal.map (MvPolynomial.map red₂) J₂_OL₂
      rw [show MvPolynomial.map red₁ q = MvPolynomial.map red₂ (MvPolynomial.map ι_1_2 q) by
        rw [MvPolynomial.map_map, hcomp_red]]
      exact Ideal.mem_map_of_mem _ ((hJ₂_OL₂_iff _).mpr fun g hg => by rw [eval₂_map, hcomp_incl]; exact (hJ₂_OL₁_iff q).mp hq g hg)
  have hred_eq : ∀ i, MvPolynomial.map red₂ (g_OL₂ i) = MvPolynomial.map red₁ (g_OL₁ i) := fun i => by
    dsimp only [g_OL₂]; rw [MvPolynomial.map_map, hcomp_red]
  have hD_eq : MvPolynomial.map (red₂.comp ι_kd₂_OL₂) D_kd₂ =
      MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd₁ := by
    dsimp only [D_kd₂]; rw [MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ D_kd₁) (RingHom.ext fun z =>
      congrArg red_OE (Subtype.ext ((hι_kd₂_val _).trans ((hι_kd12_val z).trans (hι_kd₁_val z).symm))))
  refine ⟨hJ₂_E, hfiber₂_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; refine (hJ₂_OL₂_iff f).mpr fun g hg => ?_
    have h := (hJ₂_OL₂_iff _).mp hf g hg; rw [eval₂_mul, eval₂_C] at h
    exact (mul_eq_zero.mp h).resolve_left hπL₂_ne
  · intro q hq; refine (hJ₂_OL₂_iff q).mpr fun g hg => ?_
    have h1 := map_unitEqs inclL₂ m q hq
    rw [← eval_map]
    exact (mem_unitEqs_iff (K := E) (n := m) (matPt g)).mpr ⟨g, by funext ⟨bl, i, j⟩; cases bl <;> rfl⟩ _ h1
  · intro i; refine (hJ₂_OL₂_iff _).mpr fun g hg => ?_
    dsimp only [g_OL₂]; rw [eval₂_map, hcomp_incl]; exact (hJ₂_OL₁_iff _).mp (hg_mem₁ i) g hg
  · intro h hh; rw [hD_eq]
    simpa only [hred_eq] using hD_span₁ h hh
  · rw [hD_eq]; exact hD_one₁
  · simpa only [hred_eq] using hjac_one₁

/-- Extract the linear coefficient of `U` on a nonzero pinning entry `(i₀, j₀)` from `FullPair.data.start`
and verify it equals `u i₀ j₀ ≠ 0`. -/
private lemma fullPair_entry_linear_ne_zero {K : Type} [Field K] [IsAlgClosed K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ} {T : TorusChart r G}
    {w : Fin m → Fin r → ℤ} (ht : ∀ t, (T.t t).val = torUnit w t)
    {α β : Fin r → ℤ} (hα : α ≠ 0) {Y : Matrix (Fin m) (Fin m) K}
    (hpin : Orbit4.pinning G w α Y) {U V : K → G}
    (hFP : PinFlag.FullPair T w α β Y U V) :
    ∃ (i₀ j₀ : Fin m) (cU : K), cU ≠ 0 ∧ ∀ x : K, (U x).val.val i₀ j₀ = cU * x := by
  obtain ⟨i₀, j₀, hY_ne, hw⟩ := pinning_exists_ne_zero ht hpin
  obtain ⟨cU, hcU⟩ := rootMap_entry_linear_eq ht hα hFP.pos hw
  obtain ⟨P, hP, hj⟩ := hFP.data.start
  have hP_eq : P (true, i₀, j₀) = C cU * X () := MvPolynomial.funext fun t => by
    have h1 := hP t (true, i₀, j₀)
    have h2 : eval t (C cU * X ()) = cU * t () := by simp
    exact h1.trans ((hcU (t ())).trans h2.symm)
  have hjet := hj (true, i₀, j₀)
  rw [hP_eq] at hjet
  have hjet_val : Orbit4.jet (0 : Unit → K) 1 (C cU * X ()) = cU := by
    simp [Orbit4.jet, eval₂_mul, eval₂_C, eval₂_X]
  have hcU_eq : cU = Y i₀ j₀ := hjet_val.symm.trans hjet
  exact ⟨i₀, j₀, cU, hcU_eq ▸ hY_ne, hcU⟩

/-- Lift a single simple-root `FullPair` `(U₂, V₂)` on `G₂''` and `(U_R, V_R)` on `R₂'` to
polynomial units `(pU, pV)` over `OL₂` via `RootSubgroupLift.lift_root_pair_OL`, handling all
pinning choices and scalar normalizations internally. -/
lemma pin_and_lift_root_pair
    {kd OL L E Γ₀ k : Type} [Field kd] [CommRing OL] [IsDomain OL]
    [IsDiscreteValuationRing OL] [IsAdicComplete (maximalIdeal OL) OL]
    [Field L] [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [IsAlgClosed k]
    {m r₂ c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    (v : Valuation E Γ₀)
    (hi_OE : ∀ x : OL, v (i_L_E (i_OL_L x)) ≤ 1)
    (hL_OE : ∀ x : L, v (i_L_E x) ≤ 1 → ∃ a : OL, i_OL_L a = x)
    (red_OE : v.valuationSubring →+* k)
    (hred_OE_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (hred_compat : ∀ x : OL, red x = red_OE ⟨i_L_E (i_OL_L x), hi_OE x⟩)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    (G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hR₂_data : RootS.Data R₂_pairs)
    (hM_G : PinBundle.Model G₂'' w₂ R₂_pairs) (hM_R : PinBundle.Model R₂' w₂ R₂_pairs)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂'', eval₂ (i_L_E.comp i_OL_L) (matPtL g) f = 0)
    (hJ₂_tf : ∀ f, C πL * f ∈ J₂_OL → f ∈ J₂_OL)
    (hunit_J₂ : ∀ q ∈ unitEqs OL m, q ∈ J₂_OL)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map red) J₂_OL)
    (hvan_R : vanIdeal R₂' = fiber)
    (hred_R2 : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂'' →
      (hle : ∀ i j, v (g.val i j) ≤ 1) → (hlei : ∀ i j, v (g.inv i j) ≤ 1) →
      ∃ g_k : R₂', ∀ i j, g_k.val.val i j = red_OE ⟨g.val i j, hle i j⟩)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem : ∀ i, g_OL i ∈ J₂_OL)
    (hD_span : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red (g_OL i)))
    (hD_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map ι_kd_k D_kd) ≠ 0)
    (hjac_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red (g_OL i))).det ≠ 0)
    (α β : Fin r₂ → ℤ) (hαβ : (α, β) ∈ R₂_pairs)
    {T_E : TorusChart r₂ G₂''} (ht_E : ∀ t, (T_E.t t).val = torUnit w₂ t)
    {T_k : TorusChart r₂ R₂'} (ht_k : ∀ t, (T_k.t t).val = torUnit w₂ t)
    {uG : Matrix (Fin m) (Fin m) E} (huG : Orbit4.pinning G₂'' w₂ α uG)
    {uR : Matrix (Fin m) (Fin m) k} (huR : Orbit4.pinning R₂' w₂ α uR)
    {U V : E → G₂''} (hFP_G : PinFlag.FullPair T_E w₂ α β uG U V)
    {U_R V_R : k → R₂'} (hFP_R : PinFlag.FullPair T_k w₂ α β uR U_R V_R) :
    ∃ (pU pV : (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ) (s : Eˣ) (s_k : kˣ),
      (∀ x : E, evalPolyUnit (i_L_E.comp i_OL_L) pU x = (U ((s : E) * x)).val) ∧
      (∀ x : E, evalPolyUnit (i_L_E.comp i_OL_L) pV x = (V ((s⁻¹ : Eˣ) * x)).val) ∧
      (∀ x : k, evalPolyUnit red pU x = (U_R ((s_k : k) * x)).val) ∧
      (∀ x : k, evalPolyUnit red pV x = (V_R ((s_k⁻¹ : kˣ).val * x)).val) := by
  have hα_ne : α ≠ 0 := ((hM_R.2.2.2.2.2.2 α β).mp hαβ).1.1
  have hpair : PinCheck.dot α β = 2 := ((hM_R.2.2.2.2.2.2 α β).mp hαβ).2.1
  have hneg_G : (-α, -β) ∈ R₂_pairs := by
    have h := hR₂_data.2.2.1 (α, β) hαβ (α, β) hαβ
    have heq : (α - PinCheck.dot α β • α, β - PinCheck.dot α β • β) = (-α, -β) :=
      Prod.ext (funext fun i => by change α i - PinCheck.dot α β * α i = -α i; rw [hpair]; ring)
        (funext fun i => by change β i - PinCheck.dot α β * β i = -β i; rw [hpair]; ring)
    exact heq ▸ h
  obtain ⟨vG, hvG⟩ := ((hM_G.2.2.2.2.2.2 (-α) (-β)).mp hneg_G).1.2
  obtain ⟨vR, hvR⟩ := ((hM_R.2.2.2.2.2.2 (-α) (-β)).mp hneg_G).1.2
  obtain ⟨i₀, j₀, cU, hcU_ne, hcU⟩ := fullPair_entry_linear_ne_zero ht_k hα_ne huR hFP_R
  obtain ⟨V_R0, U_R0, hFP_R_neg⟩ := PinFlag.model_pair hM_R ht_k hneg_G hvR
  obtain ⟨i₁, j₁, cV0, hcV0_ne, hcV0⟩ :=
    fullPair_entry_linear_ne_zero ht_k (neg_ne_zero.mpr hα_ne) hvR hFP_R_neg
  -- Match `V_R` with `V_R0` via `hFP_R_neg.data.pos.full`.
  have hsc_V : ∀ t ∈ PinRigidity.TSet R₂' w₂, ∀ a : k,
      PinRigidity.Scales V_R0 t a → PinRigidity.Scales V_R t a := by
    rintro t ⟨r0, hr0⟩ a hsc x
    have ht_eq : T_k.t r0 = t.val := Units.ext ((ht_k r0).trans hr0.symm)
    have hraw1 := hFP_R_neg.pos.2.2.2.2.2.2 r0 1; rw [ht_eq, mul_one] at hraw1
    have h2 := hFP_R.neg.2.2.2.2.2.2 r0 x; rw [ht_eq] at h2
    have h1 : (V_R0 a).val = t.val * (V_R0 1).val * t.val⁻¹ := by
      have hm := congrArg (· * t.val⁻¹) (congrArg Subtype.val (hsc 1))
      simpa [mul_one, mul_assoc] using hm.symm
    have heq_a : (wtEval (-α) r0 : k) = a := by
      have h3 : (V_R0 a).val = (V_R0 (wtEval (-α) r0 : k)).val := h1.trans hraw1
      obtain ⟨q, hq⟩ := hFP_R_neg.pos.2.2.2.2.2.1
      have hev : (fun b : Fin m × Fin m => (V_R0 a).val.val b.1 b.2) =
          fun b => (V_R0 (wtEval (-α) r0 : k)).val.val b.1 b.2 := by rw [h3]
      exact (hq (wtEval (-α) r0 : k)).symm.trans (by rw [← hev]; exact hq a)
    exact Subtype.ext (show t.val * (V_R x).val = (V_R (a * x)).val * t.val by
      rw [← heq_a]; have := congrArg (· * t.val) h2; simpa [mul_assoc] using this)
  have hpoly_VR : ∃ P : Bool × Fin m × Fin m → MvPolynomial Unit k,
      ∀ (t : Unit → k) z, eval t (P z) = matPt (V_R (t ())).val z := by
    obtain ⟨pV, hpV, _⟩ := rootMap_poly_equivariant ht_k hFP_R.neg
    refine ⟨fun z => Polynomial.eval₂ C (X ()) (if z.1 then pV.val z.2.1 z.2.2 else pV.inv z.2.1 z.2.2), fun t z => ?_⟩
    have h := Polynomial.hom_eval₂ (if z.1 then pV.val z.2.1 z.2.2 else pV.inv z.2.1 z.2.2) C (eval t) (X ())
    rw [show (eval t).comp C = RingHom.id k from RingHom.ext fun r => by simp] at h
    rw [h, eval_X]
    rcases z with ⟨bl, i, j⟩; have hp := hpV (t ()); cases bl
    · exact congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.inv i j) hp
    · exact congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val i j) hp
  obtain ⟨c_raw, hc_raw_1⟩ := hFP_R_neg.data.pos.full V_R (Subtype.ext hFP_R.neg.2.1) hpoly_VR hsc_V
  have hc_raw : ∀ x : k, V_R x = V_R0 (c_raw * x) := fun x => by
    by_cases hx : x = 0
    · rw [hx, mul_zero]; exact (Subtype.ext hFP_R.neg.2.1).trans hFP_R_neg.data.pos.zero.symm
    · obtain ⟨t, ht, hsc⟩ := hFP_R_neg.data.pos.scales x hx
      have h1 : t * V_R 1 = V_R x * t := by simpa [mul_one] using hsc_V t ht x hsc 1
      have h2 : t * V_R0 c_raw = V_R0 (x * c_raw) * t := hsc c_raw
      rw [hc_raw_1] at h1
      exact mul_right_cancel (h1.symm.trans (by rw [mul_comm c_raw x]; exact h2))
  have hc_raw_ne : c_raw ≠ 0 := fun h0 => by
    obtain ⟨q, hq⟩ := hFP_R.neg.2.2.2.2.2.1
    have h1 := hc_raw 1; have h0' := hc_raw 0; rw [h0, zero_mul] at h1 h0'
    have hev : (fun b : Fin m × Fin m => (V_R 1).val.val b.1 b.2) = fun b => (V_R 0).val.val b.1 b.2 := by
      rw [show (V_R 1).val = (V_R 0).val from congrArg Subtype.val (h1.trans h0'.symm)]
    have hq1 : eval (fun b : Fin m × Fin m => (V_R 1).val.val b.1 b.2) q = 1 := hq 1
    have hq0 : eval (fun b : Fin m × Fin m => (V_R 0).val.val b.1 b.2) q = 0 := hq 0
    exact one_ne_zero (hq1.symm.trans (by rw [hev]; exact hq0))
  let s₀ : kˣ := Units.mk0 cU⁻¹ (inv_ne_zero hcU_ne)
  let hFP_R' := fullPair_scale hFP_R s₀
  let cV_k : kˣ := Units.mk0 (cV0 * c_raw * cU) (mul_ne_zero (mul_ne_zero hcV0_ne hc_raw_ne) hcU_ne)
  have hUR_norm : ∀ x : k, (U_R ((s₀ : k) * x)).val.val i₀ j₀ = x := fun x => by
    rw [hcU]; change cU * (cU⁻¹ * x) = x; field_simp [hcU_ne]
  have hVR_norm : ∀ x : k, (V_R ((s₀⁻¹ : kˣ).val * x)).val.val i₁ j₁ = (cV_k : k) * x := fun x => by
    have h1 : (V_R ((s₀⁻¹ : kˣ).val * x)).val = (V_R0 (c_raw * ((s₀⁻¹ : kˣ).val * x))).val :=
      congrArg Subtype.val (hc_raw _)
    rw [h1, hcV0]; dsimp only [s₀, cV_k]; simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]; ring
  have huR' : Orbit4.pinning R₂' w₂ α ((s₀ : k) • uR) := by
    rw [PinLines.pin_iff ht_k]; obtain ⟨h1, h2, h3⟩ := (PinLines.pin_iff ht_k).mp huR
    exact ⟨smul_ne_zero s₀.ne_zero h1, Submodule.smul_mem _ (s₀ : k) h2, fun t => by
      rw [Matrix.mul_smul, Matrix.smul_mul, h3 t, smul_comm]⟩
  have hvR' : Orbit4.pinning R₂' w₂ (-α) ((cV_k : k) • vR) := by
    rw [PinLines.pin_iff ht_k]; obtain ⟨h1, h2, h3⟩ := (PinLines.pin_iff ht_k).mp hvR
    exact ⟨smul_ne_zero cV_k.ne_zero h1, Submodule.smul_mem _ (cV_k : k) h2, fun t => by
      rw [Matrix.mul_smul, Matrix.smul_mul, h3 t, smul_comm]⟩
  have hi0j0' : ((s₀ : k) • uR) i₀ j₀ ≠ 0 := by
    change (s₀ : k) * uR i₀ j₀ ≠ 0
    refine mul_ne_zero s₀.ne_zero (fun hz => ?_)
    obtain ⟨P, hP, hj⟩ := hFP_R.data.start
    have hP_eq : P (true, i₀, j₀) = C cU * X () := MvPolynomial.funext fun t => by
      exact (hP t (true, i₀, j₀)).trans ((hcU (t ())).trans (by simp))
    have hjt := hj (true, i₀, j₀); rw [hP_eq] at hjt
    have hc_eq : cU = uR i₀ j₀ := by
      have : Orbit4.jet (0 : Unit → k) 1 (C cU * X ()) = cU := by simp [Orbit4.jet, eval₂_mul, eval₂_C, eval₂_X]
      exact this.symm.trans hjt
    exact hcU_ne (hc_eq.trans hz)
  have hi1j1' : ((cV_k : k) • vR) i₁ j₁ ≠ 0 := by
    change (cV_k : k) * vR i₁ j₁ ≠ 0
    obtain ⟨P, hP, hj⟩ := hFP_R_neg.data.start
    have hP_eq : P (true, i₁, j₁) = C cV0 * X () := MvPolynomial.funext fun t => by
      exact (hP t (true, i₁, j₁)).trans ((hcV0 (t ())).trans (by simp))
    have hjt := hj (true, i₁, j₁); rw [hP_eq] at hjt
    have hc_eq : cV0 = vR i₁ j₁ := by
      have : Orbit4.jet (0 : Unit → k) 1 (C cV0 * X ()) = cV0 := by simp [Orbit4.jet, eval₂_mul, eval₂_C, eval₂_X]
      exact this.symm.trans hjt
    exact mul_ne_zero cV_k.ne_zero (hc_eq ▸ hcV0_ne)
  obtain ⟨pU, pV, s, hpU_E, hpV_E, hpU_k, hpV_k⟩ :=
    lift_root_pair_OL hπL i_OL_L i_L_E hi_OL_L hi_L_E v hi_OE hL_OE
      red_OE hred_OE_ker hred_OE_surj red hred_ker hred_compat ι_kd_OL ι_kd_k hcomm hred_surj
      G₂'' R₂' w₂ R₂_pairs hM_G hM_R J₂_OL hJ₂_iff hJ₂_tf hunit_J₂ fiber hfiber_eq hvan_R hred_R2
      cols g_OL D_kd hg_mem hD_span hD_one hjac_one α β hαβ ht_E ht_k huG huR' hvG hvR'
      hFP_G hFP_R' hi0j0' hi1j1' cV_k hUR_norm hVR_norm
  refine ⟨pU, pV, s, s₀,
    fun x => by
      have h := hpU_E x
      refine (?_ : evalPolyUnit (i_L_E.comp i_OL_L) pU x = _).trans h
      apply Units.ext; apply Matrix.ext; intro i j
      change Polynomial.eval₂ (i_L_E.comp i_OL_L) x (pU.val i j) =
        Polynomial.eval x (Polynomial.map (i_L_E.comp i_OL_L) (pU.val i j))
      rw [Polynomial.eval_map],
    fun x => by
      have h := hpV_E x
      refine (?_ : evalPolyUnit (i_L_E.comp i_OL_L) pV x = _).trans h
      apply Units.ext; apply Matrix.ext; intro i j
      change Polynomial.eval₂ (i_L_E.comp i_OL_L) x (pV.val i j) =
        Polynomial.eval x (Polynomial.map (i_L_E.comp i_OL_L) (pV.val i j))
      rw [Polynomial.eval_map],
    fun x => by
      have h := hpU_k x
      have heq : evalPolyUnit red pU x =
          Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
            (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pU) := by
        apply Units.ext; apply Matrix.ext; intro i j
        change Polynomial.eval₂ red x (pU.val i j) = Polynomial.eval x (Polynomial.map red (pU.val i j))
        rw [Polynomial.eval_map]
      rw [heq, h],
    fun x => by
      have h := hpV_k x
      have heq : evalPolyUnit red pV x =
          Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
            (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV) := by
        apply Units.ext; apply Matrix.ext; intro i j
        change Polynomial.eval₂ red x (pV.val i j) = Polynomial.eval x (Polynomial.map red (pV.val i j))
        rw [Polynomial.eval_map]
      rw [heq, h]⟩

end
end V4UMPA

import New.Colmez.AdelicTensorRestrict

/-!
# The identity (6.2.1) for pure tensors that are standard outside a finite set

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2: for `V = V₁ ⊕ V₂` over a totally real
field `K`, Schwartz functions `Φ = ⊗ φ_v` on `V` and `Φ₁ = ⊗ φ₁_v` on `V₁` that are standard at
the real places and at the finite places outside a finite set `S`, and `g ∈ GL₂(𝔸)`,

`r_V(g) Φ ((x, 0), u) = (∏ᶠ v, c_v(g)) · r_{V₁}(g) Φ₁ (x, u)`   (`x ∈ V₁(K)`, `u ∈ K^×`),

where `c_v(g) = (conj ρ_v(g_v) δ_v(g_v))^{m₂}` at a real place, `c_w(g) = ε_w(g_w) δ_w(g_w)^{m₂}`
at a finite place outside `S` (`restrictFactor`), provided that at the places of `S` the two
local functions agree at the point after applying `g_w` (the hypothesis `hS`; it holds for `g_w`
in a small open subgroup).

* `restrictFactor`, `finite_mulSupport_restrictFactor`;
* **`weilRep_std_sum_restrict`**.

Consumer: `PseudoThetaSeries.lean`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Filter Complex Function

open scoped ComplexConjugate

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  {D : WeilDatum K w n}

omit [Fintype n] in
lemma nonarchDelta_one : nonarchDelta (1 : Matrix (Fin 2) (Fin 2) (LocField w)) = 1 := by
  simp [nonarchDelta]

omit [Fintype n] in
/-- `δ_w = 1` on `GL₂(O_w)`. -/
lemma nonarchDelta_of_integral (κ : GL (Fin 2) (LocField w)) (hκ : ∀ i j, κ.1 i j ∈ LocInt w)
    (hdet : Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1) :
    nonarchDelta κ.1 = 1 := by
  have h := nonarchDelta_mul_of_integral (1 : Matrix (Fin 2) (Fin 2) (LocField w)) κ.1
    (fun i j ↦ (mem_LocInt_iff_norm_le_one K).1 (hκ i j)) (by
      have h1 : κ.1.det = ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) := by
        rw [GeneralLinearGroup.val_det_apply]
      rw [h1]
      exact norm_eq_one_of_valued_eq_one (K := K) (w := w) hdet)
  rw [one_mul] at h
  rw [h, nonarchDelta_one]

lemma unramSign_one : D.unramSign 1 = 1 := by
  unfold unramSign
  rw [map_one, map_one, Units.val_one, nonarchDelta_one, ofReal_one, one_pow, div_one]
  change (stdSim K w n : (n → LocField w) × (LocField w)ˣ → ℂ) (0, 1) = 1
  change (if Valued.v (((1 : (LocField w)ˣ)) : LocField w) = 1 then
    stdSchwartz K w n 0 else 0) = 1
  rw [ite_eq_left (by simp)]
  exact stdSchwartz_of_mem (x := (0 : n → LocField w)) fun i ↦ zero_mem _

/-- The sign of an unramified datum is `1` on `GL₂(O_w)`. -/
lemma IsUnramified.unramSign_of_integral (hD : D.IsUnramified) (κ : GL (Fin 2) (LocField w))
    (hκ : ∀ i j, κ.1 i j ∈ LocInt w)
    (hdet : Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1) :
    D.unramSign κ = 1 := by
  have h := hD.unramSign_mul_integral 1 κ hκ hdet
  rw [one_mul] at h
  rw [h, unramSign_one]

end WeilDatum

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n₁ n₂ : Type}
  [Fintype n₁] [Fintype n₂] (𝒟₁ : AdelicWeilDatum K n₁) (𝒟₂ : AdelicWeilDatum K n₂)
  (hd : ∀ w, (𝒟₂.fin w).d = (𝒟₁.fin w).d)

open scoped Classical in
/-- The local factors of the identity (6.2.1): `(conj ρ_v δ_v)^{m₂}` at a real place,
`ε_w δ_w^{m₂}` at a finite place outside `S`, and `1` at the places of `S`. -/
def restrictFactor (S : Finset (FinPlace K)) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    Place K → ℂ
  | .inl w => if w ∈ S then 1 else
      (𝒟₂.fin w).unramSign (evalFiniteGL K w g) *
        ((nonarchDelta (evalFiniteGL K w g).1 : ℝ) : ℂ) ^ (𝒟₂.fin w).m
  | .inr v => (conj (realRho (realGL K v g).1) * ((realDelta (realGL K v g).1 : ℝ) : ℂ)) ^
      (𝒟₂.real v).m

/-- Almost all local factors are `1`. -/
theorem finite_mulSupport_restrictFactor (S : Finset (FinPlace K))
    (hur : ∀ w, w ∉ S → (𝒟₂.fin w).IsUnramified) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    (mulSupport (𝒟₂.restrictFactor S g)).Finite := by
  classical
  refine (((finite_not_integralGL K g).image Sum.inl).union
    (Set.finite_range (Sum.inr : InfinitePlace K → Place K))).subset ?_
  rintro (w | v) hv
  · left
    refine ⟨w, ?_, rfl⟩
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_not] at hcon
    refine hv ?_
    change (if w ∈ S then (1 : ℂ) else _) = 1
    by_cases hw : w ∈ S
    · rw [ite_eq_left hw]
    · rw [ite_eq_right hw, (hur w hw).unramSign_of_integral _ hcon.1 hcon.2,
        WeilDatum.nonarchDelta_of_integral _ hcon.1 hcon.2]
      simp
  · right
    exact ⟨v, rfl⟩

omit [Fintype n₁] [Fintype n₂] in
lemma ratPoint_sum_inl (x : n₁ → K) (u : Kˣ) (w : FinPlace K) :
    ratPoint (Sum.elim x (0 : n₂ → K)) u (.inl w) =
      (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) := by
  change ((fun i ↦ algebraMap K (LocField w) (Sum.elim x (0 : n₂ → K) i)), locUnit w u) = _
  congr 1
  funext i
  rcases i with i | j
  · rfl
  · simp

omit [Fintype n₁] [Fintype n₂] in
lemma ratPoint_sum_inr (x : n₁ → K) (u : Kˣ) (v : InfinitePlace K) :
    ratPoint (Sum.elim x (0 : n₂ → K)) u (.inr v) =
      (Sum.elim (fun i ↦ realEmb K v (x i)) 0, Units.map (realEmb K v).toMonoidHom u) := by
  change ((fun i ↦ realEmb K v (Sum.elim x (0 : n₂ → K) i)),
    Units.map (realEmb K v).toMonoidHom u) = _
  congr 1
  funext i
  rcases i with i | j
  · rfl
  · simp

/-- **The identity (6.2.1) for pure tensors standard outside `S`**: for `V = V₁ ⊕ V₂` with `V₂`
unramified outside `S`, pure tensors `⊗ φ_v` on `V` and `⊗ φ₁_v` on `V₁` that are standard at
the real places and at the finite places outside `S`, `g ∈ GL₂(𝔸)`, `x ∈ V₁(K)`, `u ∈ K^×`:
if at each `w ∈ S` the functions `r_V(g_w) φ_w` and `r_{V₁}(g_w) φ₁_w` agree at the point, then
`r_V(g)(⊗ φ_v)((x, 0), u) = (∏ᶠ v, c_v(g)) · r_{V₁}(g)(⊗ φ₁_v)(x, u)`. -/
theorem weilRep_std_sum_restrict (S : Finset (FinPlace K))
    (hur : ∀ w, w ∉ S → (𝒟₂.fin w).IsUnramified)
    {φ : ∀ v, (𝒟₁.sum 𝒟₂ hd).space v} (hφ : ∀ᶠ v in cofinite, φ v = (𝒟₁.sum 𝒟₂ hd).std v)
    {φ₁ : ∀ v, 𝒟₁.space v} (hφ₁ : ∀ᶠ v in cofinite, φ₁ v = 𝒟₁.std v)
    (hstd : ∀ w, w ∉ S → φ (.inl w) = stdSim K w (n₁ ⊕ n₂))
    (hstd₁ : ∀ w, w ∉ S → φ₁ (.inl w) = stdSim K w n₁)
    (hreal : ∀ v, φ (.inr v) = ((𝒟₁.real v).sum (𝒟₂.real v)).stdSim)
    (hreal₁ : ∀ v, φ₁ (.inr v) = (𝒟₁.real v).stdSim)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : n₁ → K) (u : Kˣ)
    (hS : ∀ w ∈ S,
      (((𝒟₁.fin w).sum (𝒟₂.fin w) (hd w)).simRepGL (evalFiniteGL K w g) (φ (.inl w)) :
          (n₁ ⊕ n₂ → LocField w) × (LocField w)ˣ → ℂ)
          (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) =
        ((𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (φ₁ (.inl w)) :
          (n₁ → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)) :
    ((𝒟₁.sum 𝒟₂ hd).weilRep g (RestrictedTensor.ptVec hφ) :
        (∀ v : Place K, placeVar K (n₁ ⊕ n₂) v) → ℂ) (ratPoint (Sum.elim x 0) u) =
      (∏ᶠ v, 𝒟₂.restrictFactor S g v) * (𝒟₁.weilRep g (RestrictedTensor.ptVec hφ₁) :
        (∀ v : Place K, placeVar K n₁ v) → ℂ) (ratPoint x u) := by
  classical
  refine weilRep_ptVec_sum_restrict 𝒟₁ 𝒟₂ hd g hφ hφ₁ x u (𝒟₂.restrictFactor S g)
    (𝒟₂.finite_mulSupport_restrictFactor S hur g) ?_
  rintro (w | v)
  · rw [ratPoint_sum_inl]
    change (((𝒟₁.fin w).sum (𝒟₂.fin w) (hd w)).simRepGL (evalFiniteGL K w g) (φ (.inl w)) :
        (n₁ ⊕ n₂ → LocField w) × (LocField w)ˣ → ℂ)
        (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) =
      (if w ∈ S then (1 : ℂ) else _) *
        ((𝒟₁.fin w).simRepGL (evalFiniteGL K w g) (φ₁ (.inl w)) :
          (n₁ → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)
    by_cases hw : w ∈ S
    · rw [ite_eq_left hw, one_mul]
      exact hS w hw
    · rw [ite_eq_right hw, hstd w hw, hstd₁ w hw]
      exact WeilDatum.simRepGL_stdSim_sum_restrict (𝒟₁.fin w) (𝒟₂.fin w) (hd w) (hur w hw) _ _ _
  · rw [ratPoint_sum_inr]
    change (((𝒟₁.real v).sum (𝒟₂.real v)).simRepGL (realGL K v g) (φ (.inr v)) :
        (n₁ ⊕ n₂ → ℝ) × ℝˣ → ℂ)
        (Sum.elim (fun i ↦ realEmb K v (x i)) 0, Units.map (realEmb K v).toMonoidHom u) =
      (conj (realRho (realGL K v g).1) * ((realDelta (realGL K v g).1 : ℝ) : ℂ)) ^
          (𝒟₂.real v).m *
        ((𝒟₁.real v).simRepGL (realGL K v g) (φ₁ (.inr v)) : (n₁ → ℝ) × ℝˣ → ℂ)
          ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u)
    rw [hreal v, hreal₁ v]
    exact RealWeilDatum.simRepGL_stdSim_sum_restrict' (𝒟₁.real v) (𝒟₂.real v) _ _ _

end AdelicWeilDatum

end ERH.Colmez

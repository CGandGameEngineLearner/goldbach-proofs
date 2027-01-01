import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Orbital
import Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent

/- For each stable exponent we perturb the diagonal by a regular integral unit.
The graded unipotent filtration counts the fibres of the commutator on right
cosets. Pairing opposite roots turns the modulus normalization into an
invariant weight. A fixed Weyl representative transports the orbital counts,
so the two normalized sections have the same spherical sums.

The proof uses the registered reductive Weyl group lemmas of LiuWeyl, the ICv
change of field lemmas, the DGL and GD semilinear results, and the LFD
description of the unramified local group. The action of the specified
Frobenius on constants is checked separately before using that description. -/


section
namespace SatakeSection

open DoubleCoset

section Group

variable {G : Type} [Group G] {K : Subgroup G}

def Reps (K : Subgroup G) (b : G) (R : Finset G) : Prop :=
  (∀ a ∈ R, a ∈ doubleCoset b K K) ∧
    ∀ a : G, a ∈ doubleCoset b K K → ∃! y : ↥R, y.val⁻¹ * a ∈ K

def SectionLaw (K : Subgroup G) (f : G → ℂ) : Prop :=
  f 1 = 1 ∧
  (∀ x k, k ∈ K → f (x*k) = f x) ∧
  ∀ x, ∃ k ∈ K, ∀ y, f (x*y) = f x * f (k*y)

lemma act_mem {b x k : G} (hx : x ∈ doubleCoset b K K) (hk : k ∈ K) :
    k*x ∈ doubleCoset b K K := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_doubleCoset.mp hx
  exact mem_doubleCoset.mpr ⟨k*u, K.mul_mem hk hu, v, hv, by simp only [mul_assoc]⟩

lemma rev_mem {x y k : G} (h : y⁻¹ * (k*x) ∈ K) :
    x⁻¹ * (k⁻¹*y) ∈ K := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using K.inv_mem h

lemma reindex {b k : G} {R S : Finset G} {f : G → ℂ}
    (hf : ∀ x t, t ∈ K → f (x*t) = f x) (hk : k ∈ K)
    (hR : Reps K b R) (hS : Reps K b S) :
    (∑ x ∈ R, f (k*x)) = ∑ y ∈ S, f y := by
  classical
  have hForward (x : G) (hx : x ∈ R) := hS.2 _ (act_mem (hR.1 x hx) hk)
  have hReverse (y : G) (hy : y ∈ S) := hR.2 _ (act_mem (hS.1 y hy) (K.inv_mem hk))
  choose i hi using fun x hx => (hForward x hx).exists
  choose j hj using fun y hy => (hReverse y hy).exists
  refine Finset.sum_bij' (fun x hx => (i x hx).val) (fun y hy => (j y hy).val)
    (fun x hx => (i x hx).property) (fun y hy => (j y hy).property) ?_ ?_ ?_
  · intro x hx
    exact congrArg Subtype.val ((hReverse _ (i x hx).property).unique
      (hj _ (i x hx).property) (show (⟨x,hx⟩ : ↥R).val⁻¹ * _ ∈ K from rev_mem (hi x hx)))
  · intro y hy
    have hm : y⁻¹ * (k * (j y hy).val) ∈ K := by
      simpa only [inv_inv] using rev_mem (hj y hy)
    exact congrArg Subtype.val ((hForward _ (j y hy).property).unique
      (hi _ (j y hy).property) (show (⟨y,hy⟩ : ↥S).val⁻¹ * _ ∈ K from hm))
  · intro x hx
    simpa only [mul_inv_cancel_left] using hf (i x hx).val _ (hi x hx)

lemma reps_one (K : Subgroup G) : Reps K 1 {1} := by
  classical
  constructor
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact mem_doubleCoset_self K K 1
  · intro x hx
    have hxK : x ∈ K := by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_doubleCoset.mp hx
      simpa only [mul_one] using K.mul_mem hu hv
    refine ⟨⟨1, Finset.mem_singleton_self 1⟩, ?_, ?_⟩
    · change (1 : G)⁻¹ * x ∈ K
      simpa only [inv_one, one_mul] using hxK
    · intro y _
      exact Subtype.ext (Finset.mem_singleton.mp y.property)

noncomputable def value (f : G → ℂ) (p : Finset G → Prop) : ℂ := by
  classical
  exact if h : ∃ R, p R then ∑ y ∈ h.choose, f y else 0

lemma value_eq {b : G} {R : Finset G} {f : G → ℂ}
    (hf : SectionLaw K f) (hR : Reps K b R) :
    value f (Reps K b) = ∑ y ∈ R, f y := by
  classical
  have h : ∃ S, Reps K b S := ⟨R, hR⟩
  unfold value
  rw [dif_pos h]
  simpa only [one_mul] using reindex hf.2.1 K.one_mem h.choose_spec hR

lemma bi (K : Subgroup G) (f : G → ℂ) (b x y : G) (hx : x ∈ K) (hy : y ∈ K) :
    value f (Reps K (x*b*y)) = value f (Reps K b) := by
  have h : x*b*y ∈ doubleCoset b K K := mem_doubleCoset.mpr ⟨x,hx,y,hy,rfl⟩
  have hp : Reps K (x*b*y) = Reps K b := by
    funext R
    unfold Reps
    rw [doubleCoset_eq_of_mem h]
  rw [hp]

lemma eigen {b : G} {R : Finset G} {f : G → ℂ}
    (hf : SectionLaw K f) (hR : Reps K b R) (x : G) :
    (∑ y ∈ R, f (x*y)) = (∑ y ∈ R, f y) * f x := by
  obtain ⟨k, hk, he⟩ := hf.2.2 x
  calc
    _ = ∑ y ∈ R, f x * f (k*y) := Finset.sum_congr rfl (fun y _ => he y)
    _ = _ := by rw [← Finset.mul_sum, reindex hf.2.1 hk hR hR, mul_comm]

lemma convolution {φ ψ : G → ℂ} (hf : SectionLaw K φ) (hg : SectionLaw K ψ) :
    (∀ b R, Reps K b R → (∑ y ∈ R, φ y) = ∑ y ∈ R, ψ y) ↔
    ∃ χ : G → ℂ,
      (∀ b x y, x ∈ K → y ∈ K → χ (x*b*y) = χ b) ∧ χ 1 = 1 ∧
      (∀ b R, Reps K b R → ∀ x : G,
        (∑ y ∈ R, φ (x*y)) = χ b * φ x ∧ (∑ y ∈ R, ψ (x*y)) = χ b * ψ x) ∧
      ∀ a b S R, Reps K a S → Reps K b R →
        (∑ x ∈ S, ∑ y ∈ R, φ (x*y)) = χ a * χ b ∧
        (∑ x ∈ S, ∑ y ∈ R, ψ (x*y)) = χ a * χ b := by
  constructor
  · intro heq
    let χ := fun b : G => value φ (Reps K b)
    have eqφ (b : G) (R : Finset G) (hr : Reps K b R) : χ b = ∑ y ∈ R, φ y :=
      value_eq hf hr
    have eqψ (b : G) (R : Finset G) (hr : Reps K b R) : χ b = ∑ y ∈ R, ψ y :=
      (eqφ b R hr).trans (heq b R hr)
    have eφ (b : G) (R : Finset G) (hr : Reps K b R) (x : G) :
        (∑ y ∈ R, φ (x*y)) = χ b * φ x := by rw [eqφ b R hr, eigen hf hr]
    have eψ (b : G) (R : Finset G) (hr : Reps K b R) (x : G) :
        (∑ y ∈ R, ψ (x*y)) = χ b * ψ x := by rw [eqψ b R hr, eigen hg hr]
    refine ⟨χ, bi K φ, ?_, fun b R hr x => ⟨eφ b R hr x, eψ b R hr x⟩, ?_⟩
    · rw [eqφ _ _ (reps_one K), Finset.sum_singleton, hf.1]
    · intro a b S R hs hr
      constructor
      · simp_rw [eφ b R hr]
        rw [← Finset.mul_sum, ← eqφ a S hs, mul_comm]
      · simp_rw [eψ b R hr]
        rw [← Finset.mul_sum, ← eqψ a S hs, mul_comm]
  · rintro ⟨χ, _, _, he, _⟩ b R hr
    obtain ⟨hφ, hψ⟩ := he b R hr 1
    simp only [one_mul, hf.1, hg.1, mul_one] at hφ hψ
    exact hφ.trans hψ.symm

end Group

section Upper

variable {E : Type} [Field E] {n r : ℕ}
  {H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ} {K : Subgroup H}
  {t : E} {w : Fin n → Fin r → ℤ} {h : Fin r → ℤ}

def pair (x y : Fin r → ℤ) := ∑ i, x i * y i

lemma pair_add (x a b : Fin r → ℤ) :
    pair x (a+b) = pair x a + pair x b := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

def Upper (t : E) (w : Fin n → Fin r → ℤ) (h : Fin r → ℤ)
    (b : H) (e : Fin r → ℤ) : Prop :=
  ∀ i j, pair (w i) h ≤ pair (w j) h →
    b.val.val i j = if i=j then t ^ pair (w i) e else 0

lemma upper_one : Upper t w h (1 : H) 0 := by
  intro i j _
  change (1 : Matrix (Fin n) (Fin n) E) i j = _
  simp [Matrix.one_apply, pair]

lemma upper_mul {b c : H} {e d : Fin r → ℤ} (ht : t ≠ 0)
    (hb : Upper t w h b e) (hc : Upper t w h c d) : Upper t w h (b*c) (e+d) := by
  intro i j hij
  change (b.val.val * c.val.val) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [hb i i le_rfl, if_pos rfl, hc i j hij]
    by_cases he : i = j
    · simp only [if_pos he, pair_add, zpow_add₀ ht]
    · simp only [if_neg he, mul_zero]
  · intro l _ hli
    by_cases hl : pair (w i) h ≤ pair (w l) h
    · rw [hb i l hl, if_neg (Ne.symm hli), zero_mul]
    · have hlj : pair (w l) h < pair (w j) h := lt_of_lt_of_le (lt_of_not_ge hl) hij
      have hne : l ≠ j := by
        intro he
        subst j
        exact lt_irrefl _ hlj
      rw [hc l j hlj.le, if_neg hne, mul_zero]

variable {k : Type} [Field k]

noncomputable def weight (ι : k ≃+* ℂ) (z : Fin r → kˣ) (Q : ℂ)
    (P : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (e : Fin r → ℤ) : ℂ :=
  (∏ i, ι (z i).val ^ e i) * Q ^ (-(∑ d ∈ P, pair d.1 e))

lemma weight_zero (ι : k ≃+* ℂ) (z : Fin r → kˣ) (Q : ℂ)
    (P : Finset ((Fin r → ℤ) × (Fin r → ℤ))) : weight ι z Q P 0 = 1 := by
  simp [weight, pair]

lemma weight_add (ι : k ≃+* ℂ) (z : Fin r → kˣ) {Q : ℂ} (hQ : Q ≠ 0)
    (P : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (e d : Fin r → ℤ) :
    weight ι z Q P (e+d) = weight ι z Q P e * weight ι z Q P d := by
  have hn (i : Fin r) : ι (z i).val ≠ 0 := by
    intro hz
    exact (z i).ne_zero (ι.injective (hz.trans (map_zero ι).symm))
  have hp : (∏ i, ι (z i).val ^ (e+d) i) =
      (∏ i, ι (z i).val ^ e i) * (∏ i, ι (z i).val ^ d i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => zpow_add₀ (hn i) _ _)
  simp only [weight, hp, pair_add, Finset.sum_add_distrib, neg_add, zpow_add₀ hQ]
  ring

lemma normalized (ι : k ≃+* ℂ) (z : Fin r → kˣ) {Q : ℂ} (hQ : Q ≠ 0)
    (P : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (ht : t ≠ 0)
    (iw : ∀ x : H, ∃ b e, Upper t w h b e ∧ ∃ a ∈ K, x = b*a)
    (f : H → ℂ)
    (hf : ∀ b e, Upper t w h b e → ∀ a ∈ K, f (b*a) = weight ι z Q P e) :
    SectionLaw K f := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul, weight_zero] using hf 1 0 upper_one 1 K.one_mem
  · intro x a ha
    obtain ⟨b, e, hb, u, hu, rfl⟩ := iw x
    rw [mul_assoc, hf b e hb _ (K.mul_mem hu ha), hf b e hb u hu]
  · intro x
    obtain ⟨b, e, hb, u, hu, rfl⟩ := iw x
    refine ⟨u, hu, ?_⟩
    intro y
    obtain ⟨c, d, hc, v, hv, he⟩ := iw (u*y)
    rw [mul_assoc, he, ← mul_assoc, hf _ _ (upper_mul ht hb hc) _ hv,
      hf b e hb u hu, hf c d hc v hv, weight_add ι z hQ]

end Upper

end SatakeSection
end


noncomputable section
namespace SatakeData.Frozen
open IsLocalRing
variable {F : Type} [Field F] {n : ℕ}

abbrev AC (F : Type) [Field F] := AlgebraicClosure F
abbrev AutF (F : Type) [Field F] := AC F ≃ₐ[F] AC F
abbrev Space (V : ValuationSubring (AC F)) := V.valuation.Completion
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def incl (V : ValuationSubring (AC F)) : AC F →+* Space V :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom

def embed (V : ValuationSubring (AC F)) : F →+* Space V :=
  (incl V).comp (algebraMap F (AC F))

def integers (V : ValuationSubring (AC F)) := (Valued.v (R:=Space V)).valuationSubring
def fieldBase (V : ValuationSubring (AC F)) := (embed V).fieldRange.topologicalClosure

def locus (V : ValuationSubring (AC F)) (σ : AutF F →* Equiv.Perm (Fin n)) :=
  closure {a : Mat n (Space V) | ∃ b : Mat n (AC F), ((∀ i j, IsSeparable F (b i j)) ∧
    ∀ g : AutF F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
    ∀ i j, a i j = incl V (b i j)}

def Inputs (p : ℕ) [Fact p.Prime] [CharP F p] (v : ValuationSubring F)
    (V : ValuationSubring (AC F)) (S : Set (MvPolynomial (Bi n) ℤ))
    (H : Subgroup (Mat n (Space V))ˣ)
    (a : Equiv.Perm (Fin n)) : Prop :=
  let K := AC (ZMod p)
  ∃ (m : ℕ) (α : K →+* AC F) (W : PowerSeries K →+* Space V) (θ : Space V →+* Space V),
    Nat.card (ResidueField v) = p ^ m ∧ 1 < p ^ m ∧
    (∀ z, W (PowerSeries.C z) = incl V (α z)) ∧
    (∀ z, θ (W z) = W (PowerSeries.map (iterateFrobenius K p m) z)) ∧
    Function.Injective W ∧
    (∀ x, x ∈ fieldBase V ↔ x ∈ Subfield.closure (Set.range W) ∧ θ x = x) ∧
    (Subfield.closure (Set.range W)).toSubring ⊓ (integers V).toSubring = W.range ∧
    LocalCriterion S H a θ W

def DescentStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] [Finite (ResidueField v)]
    (V : ValuationSubring (AC F)) (n : ℕ) (S : Set (MvPolynomial (Bi n) ℤ))
    (G : Subgroup (Mat n (AC F))ˣ) (σ : AutF F →* Equiv.Perm (Fin n))
    (δ : V.decompositionSubgroup F) (H : Subgroup (Mat n (Space V))ˣ),
    V.comap (algebraMap F (AC F)) = v →
    IsOpen (σ.ker : Set (AutF F)) → (∀ x, x ∈ G ↔ ICv.good S x) →
    (∀ g : AutF F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ a ∈ V.inertiaSubgroup F, σ a.val = 1) →
    (∀ x : V, V.valuation (δ.val x.val - x.val ^ Nat.card (ResidueField v)) < 1) →
    (∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ locus V σ) →
    Inputs p v V S H (σ δ.val)

lemma embed_mem (v : ValuationSubring F) (V : ValuationSubring (AC F))
    (hv : V.comap (algebraMap F (AC F)) = v) (x : F) :
    embed V x ∈ integers V ↔ x ∈ v := by
  change Valued.v (↑(WithVal.toVal V.valuation (algebraMap F (AC F) x)) : Space V) ≤ 1 ↔ _
  rw [Valued.valuedCompletion_apply, WithVal.valued_toVal,V.valuation_le_one_iff,
    ←ValuationSubring.mem_comap,hv]

end SatakeData.Frozen
end

section
noncomputable section
namespace SatakeData.CompletionStep
open Filter Topology TMA ResearchSupport.Defs.Ramanujan ITw EnvB IsLocalRing
variable {F K : Type} [Field F] [Field K] {v : Place F} {V : ValuationSubring (B F)}
    {p m : ℕ} [Fact p.Prime] [CharP F p] [CharP K p]

/-- Keep the embedded series ring and change the extension of Frobenius
to the one supplied in the statement. Only its action on constants and the
base parameter is needed to identify it on the embedded series. -/
lemma synchronize {γ : TMA.G F} {α : K →+* B F} {W : PS K →+* E V}
    {η : E V ≃+* E V} (data : LFD.LocalData v V α p m γ W η)
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (δ : V.decompositionSubgroup F) (hc : ∀ a, δ.val (α a) = α (a^(p^m))) :
    ∃ θ, LFD.LocalData v V α p m δ.val W θ := by
  have stableV : ∀ z ∈ V, δ.val z ∈ V := fun z hz => (δ • (⟨z,hz⟩ : V)).property
  obtain ⟨θ,hθ,co⟩ := LFD.equivComplete (v:=v) hv (g:=δ.val) stableV
  obtain ⟨t,ht,hX⟩ := data.uni
  have tend : Tendsto (fun i : ℕ => W PowerSeries.X ^ i) atTop (𝓝 0) := by
    rw [hX]
    exact genUniform v V hv t ht
  have hpar : θ (W PowerSeries.X) = W PowerSeries.X := by
    rw [hX,emb,RingHom.comp_apply,co,δ.val.commutes]
  refine ⟨θ,data.sub,data.base,?_,co,data.fix,data.card,data.hq,hθ,data.uni,data.integral⟩
  intro z
  have hsum : θ ∘ part (liftK W) (W PowerSeries.X) z =
      part (liftK W) (W PowerSeries.X) (PowerSeries.map (fr K p m) z) := by
    funext i
    simp only [Function.comp_apply,part,map_sum,map_mul,map_pow,hpar,data.base,
      RingHom.comp_apply,co,hc,PowerSeries.coeff_map,fr,iterateFrobenius_def]
  have hh := (hθ.tendsto _).comp (limitPart tend z (tailP data.sub.mem z))
  rw [hsum] at hh
  exact tendsto_nhds_unique hh (limitPart tend _ (tailP data.sub.mem _))

lemma current_data (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    (δ : V.decompositionSubgroup F)
    (hδ : ∀ x : V, V.valuation (δ.val x.val - x.val ^ Nat.card (ResidueField v.val)) < 1) :
    ∃ (m : ℕ) (α : B (ZMod p) →+* B F) (W : PS (B (ZMod p)) →+* E V) (θ : E V ≃+* E V),
      LFD.LocalData v V α p m δ.val W θ := by
  let : Algebra (ZMod p) (B F) := ZMod.algebra _ _
  let α' : B (ZMod p) →ₐ[ZMod p] B F := IsAlgClosed.lift
  let α := α'.toRingHom
  obtain ⟨a,γ,W,η,data⟩ := LFD.construct p (finiteOverB p) α (v:=v) hv
  rw [data.card] at hδ
  exact ⟨a,α,W,synchronize data hv δ
    (const_frob p V δ.val.toRingHom α _ hδ (finiteOverB p))⟩

lemma field_props {γ : TMA.G F} {α : K →+* B F} {W : PS K →+* E V}
    {η : E V ≃+* E V} (data : LFD.LocalData v V α p m γ W η) :
    (∀ x : E V, x ∈ ground (coeV V) ↔
      x ∈ Subfield.closure (Set.range W) ∧ η.toRingHom x = x) ∧
    (Subfield.closure (Set.range W)).toSubring ⊓ (O V).toSubring = W.range := by
  constructor
  · intro x
    exact ⟨fun hx => ⟨data.base_le hx,data.ground_fix hx⟩,
      fun h => data.frac_fixed h.1 h.2⟩
  ext x
  constructor
  · intro h
    exact data.mem_range h.1 h.2
  rintro ⟨z,rfl⟩
  exact ⟨Subfield.subset_closure (Set.mem_range_self _),data.sub.mem z⟩

lemma local_criterion [Finite (ResidueField v.val)] [IsAlgClosed K]
    {γ : TMA.G F} {α : K →+* B F} {W : PS K →+* E V}
    {η : E V ≃+* E V} (data : LFD.LocalData v V α p m γ W η)
    {n : ℕ} {S : Set (MvPolynomial (Bi n) ℤ)}
    {G : Subgroup (U (Fin n) (B F))} {σ : TMA.G F →* Equiv.Perm (Fin n)}
    (hv : V.comap (algebraMap F (B F)) = v.val) (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hs : EnvB.stable G σ)
    (hi : ∀ a ∈ V.inertiaSubgroup F, σ a.val = 1)
    {H : Subgroup (U (Fin n) (E V))}
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ Loc (splitD F (Fin n)) σ (coeV V)) :
    LocalCriterion S H (σ γ) η.toRingHom W := by
  intro x
  rw [hH]
  exact and_congr_right fun hx => data.fixed_iff hv ho hg hs hi x hx

end SatakeData.CompletionStep
end
end


section
namespace SatakeData.Frozen
open TMA ITw EnvB ResearchSupport.Defs.Ramanujan CompletionStep

theorem descentProof : DescentStatement := by
  intro p hp F iF hc v dv vf V n S G σ δ H hv ho hg hs hi ha hH
  let v' : Place F := ⟨v,dv⟩
  obtain ⟨m,α,W,η,data⟩ := current_data p (v:=v') hv δ ha
  have hloc : locus V σ = Loc (splitD F (Fin n)) σ (coeV V) :=
    DescJ.loc_unfold σ V
  rw [hloc] at hH
  obtain ⟨he,hO⟩ := field_props data
  exact ⟨m,α,W,η.toRingHom,data.card,data.hq,
    (fun z => DFunLike.congr_fun data.base z),data.act,data.sub.inj,he,hO,
    local_criterion data hv ho hg hs hi hH⟩

end SatakeData.Frozen
end


open SatakeData SatakeData.Frozen
set_option maxHeartbeats 3600000 in
theorem Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (g: V.decompositionSubgroup F) (H: Subgroup (M E)ˣ) (K: Subgroup H) (t: E)
      (z z': J → kˣ) (φ ψ: H → ℂ),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x: V, V.valuation ((g⁻¹).val x.val - x.val ^ q) < 1) →
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    t∈base → t ≠ 0 → (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) →
    (∀ x: H, ∃ b e, upper b e ∧ ∃ a∈K, x=b*a) →
    norm z φ → norm z' ψ →
    (∃ a: L, T u z' = a.val.val * T u z * act g.val a.val.inv) →
    ∃ χ : H → ℂ,
      (∀ b x y, x∈K → y∈K → χ (x*b*y) = χ b) ∧ χ 1 = 1 ∧
      (∀ b R, reps b R → ∀ x : H,
        (∑ y∈R, φ (x*y)) = χ b * φ x ∧ (∑ y∈R, ψ (x*y)) = χ b * ψ x) ∧
      ∀ a b S R, reps a S → reps b R →
        (∑ x∈S, ∑ y∈R, φ (x*y)) = χ a * χ b ∧
        (∑ x∈S, ∑ y∈R, ψ (x*y)) = χ a * χ b) := by
  classical
  intro p n r hp F k iF hc ik hak ι v hv hvf
    I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv hi
    g H K t z z' φ ψ base upper norm reps
    hFrob hH hK hbase ht hpi iw hφ hψ htwist
  have hq : 0 < q := Nat.card_pos
  have hQ : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  have f : SatakeSection.SectionLaw K φ :=
    SatakeSection.normalized (H := H) (w := w) (h := h) (K := K) ι z hQ pos ht iw φ hφ
  have g' : SatakeSection.SectionLaw K ψ :=
    SatakeSection.normalized (H := H) (w := w) (h := h) (K := K) ι z' hQ pos ht iw ψ hψ
  apply (SatakeSection.convolution f g').mp
  have hs (γ : Γ) := (hdual γ).2.1
  obtain ⟨m,α,W,θ,card,hcard,hcst,hact,hinj,hfld,hint,hlocal⟩ :=
    descentProof p F v V n S G σ g⁻¹ H hvv hopen hG hs hi hFrob hH
  have hcbase : (fieldBase V : Set E) = closure (Set.range (embed V)) := rfl
  have hm : t ∈ fieldBase V := hbase
  obtain ⟨htd,hpu,hdec⟩ := ground_facts v (embed V) (embed_mem v V hvv)
    (fieldBase V) hcbase t hm ht hpi
  let : CharZero k := ι.toRingHom.charZero
  let : CharP (Space V) p := CharP.of_ringHom_of_ne_zero (embed V) p (Fact.out : p.Prime).ne_zero
  have hfrob (z : B) : iterateFrobenius B p m z = z ^ q := by
    rw [iterateFrobenius_def,←card]
  have kfrob (z : AC (ZMod p)) : iterateFrobenius (AC (ZMod p)) p m z = z ^ q := by
    rw [iterateFrobenius_def,←card]
  exact supplied_sum (G:=G) (L:=L) (D:=D) (w:=w) (u:=u) (h:=h) (S:=S) (q:=q)
    p hMG hML hG hreg σ τ (g⁻¹).val (fun γ => (hdual γ).2.2.2.1)
    (hfix _) (hs _) (fun γ => (hdual γ).2.2.1) hpL α (incl V)
    (iterateFrobenius B p m) (lt_of_lt_of_eq hcard card.symm) hfrob
    (iterateFrobenius (AC (ZMod p)) p m) kfrob W θ hcst hact hinj
    (fieldBase V) (integers V).toSubring hfld hint H K hlocal hK (asUnit _ hm ht)
    htd hpu hdec iw ι (z:=z) (z':=z') (φ:=φ) (ψ:=ψ) hφ hψ htwist

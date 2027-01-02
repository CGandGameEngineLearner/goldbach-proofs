-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryTorusA.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 8b095cb01b7a356a7c05094871559b938e06a295afb9712c4930cde514212f3c.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryBridgeA

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Fast, defeq shorthand for `Units.map f.mapMatrix.toMonoidHom g` (avoids repeated `Units.map` checking). -/
abbrev um {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (g : (Matrix (Fin m) (Fin m) R)ˣ) : (Matrix (Fin m) (Fin m) S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom g

lemma um_mul {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (a b : (Matrix (Fin m) (Fin m) R)ˣ) :
    um f (a * b) = um f a * um f b := map_mul _ a b

lemma um_inv {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (a : (Matrix (Fin m) (Fin m) R)ˣ) :
    um f a⁻¹ = (um f a)⁻¹ := map_inv _ a

lemma um_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}
    (f : R →+* S) (g : S →+* T) (a : (Matrix (Fin m) (Fin m) R)ˣ) :
    um g (um f a) = um (g.comp f) a := Units.ext (Matrix.ext fun _ _ => rfl)

lemma um_congr {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (f g : R →+* S) (h : ∀ x, f x = g x) (a : (Matrix (Fin m) (Fin m) R)ˣ) :
    um f a = um g a := Units.ext (Matrix.ext fun i j => h (a.val i j))

/-- Canonical reduction homomorphism `OE.comap L.subtype →+* k` induced by `red_OE : OE →+* k`. -/
def redSub {E k : Type} [Field E] [Field k] (OE : ValuationSubring E) (red_OE : OE →+* k)
    (L : Subfield E) : OE.comap L.subtype →+* k :=
  red_OE.comp
    { toFun := fun x => ⟨x.val.val, x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }

/-- Helper: `e_res : ResidueField OL ≃+* kd` and `finSubfieldA E p (t * d)` equality. -/
lemma subfield_eq_finSubfieldA {p t d : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    {kd : Subfield E} (hkd : (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x}) :
    kd = finSubfieldA E p (t * d) :=
  SetLike.ext fun x => by
    change x ∈ (kd : Set E) ↔ x ^ (p ^ (t * d)) = x
    rw [hkd]; rfl

/-- Helper: construct `conjPolyEquiv b : R[Z m] ≃+* R[Z m]` sending `p ↦ conjPoly b p`. -/
def conjPolyEquiv {R : Type} [CommRing R] {m : ℕ} (b : (Matrix (Fin m) (Fin m) R)ˣ) :
    MvPolynomial (Bool × Fin m × Fin m) R ≃+* MvPolynomial (Bool × Fin m × Fin m) R where
  toFun := conjPoly b
  invFun := conjPoly b⁻¹
  left_inv p := by rw [conjPoly_comp, mul_inv_cancel, conjPoly_one]
  right_inv p := by rw [conjPoly_comp, inv_mul_cancel, conjPoly_one]
  map_mul' p q := map_mul (bind₁ _) p q
  map_add' p q := map_add (bind₁ _) p q

lemma map_conjPoly_eq {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (b : (Matrix (Fin m) (Fin m) R)ˣ)
    (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    MvPolynomial.map φ (conjPoly b p) =
      conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [conjPoly]
  | add p₁ p₂ h₁ h₂ =>
    have hb₁ : conjPoly b (p₁ + p₂) = conjPoly b p₁ + conjPoly b p₂ := map_add (bind₁ _) _ _
    have hb₂ : conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ p₁ + MvPolynomial.map φ p₂) =
        conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ p₁) +
        conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ p₂) := map_add (bind₁ _) _ _
    rw [hb₁, map_add, map_add, hb₂, h₁, h₂]
  | mul_X p₁ z h₁ =>
    have hb₁ : conjPoly b (p₁ * X z) = conjPoly b p₁ * conjPoly b (X z) := map_mul (bind₁ _) _ _
    have hb₂ : conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ p₁ * MvPolynomial.map φ (X z)) =
        conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ p₁) *
        conjPoly (Units.map φ.mapMatrix.toMonoidHom b) (MvPolynomial.map φ (X z)) := map_mul (bind₁ _) _ _
    rw [hb₁, map_mul, map_mul, hb₂, h₁]; congr 1
    rcases z with ⟨bl, i, j⟩
    cases bl <;> simp [conjPoly, map_sum, map_mul]

/-- Ring equivalence on `PowerSeries` induced by a coefficient `RingEquiv`. -/
private def psMapEquiv {R S : Type} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    PowerSeries R ≃+* PowerSeries S where
  toFun := PowerSeries.map e.toRingHom
  invFun := PowerSeries.map e.symm.toRingHom
  left_inv f := by ext n; simp [PowerSeries.coeff_map]
  right_inv f := by ext n; simp [PowerSeries.coeff_map]
  map_mul' f g := map_mul (PowerSeries.map e.toRingHom) f g
  map_add' f g := map_add (PowerSeries.map e.toRingHom) f g

/-- Helper: given a DVR `OL` with `e : PowerSeries kd ≃+* OL`, `e X = πL`, and `red_OE` with
kernel `v < 1`, prove `red_OE ∘ incl = 0 ↔ πL ∣ x` and surjectivity onto `kd`. -/
lemma dvr_red_ker_and_surj {E Γ₀ kd OL k : Type}
    [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL] [Field k]
    {OE : ValuationSubring E} (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (i_kd : kd →+* E)
    (incl : OL →+* E) (hincl_OE : ∀ x : OL, incl x ∈ OE)
    (red_OE : OE →+* k) (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (e : PowerSeries kd ≃+* OL) (πL : OL) (hπL : Irreducible πL)
    (_heC : ∀ z : kd, incl (e (PowerSeries.C z)) = i_kd z)
    (heX : e PowerSeries.X = πL)
    (hπL_lt : Valued.v (R := E) (incl πL) < 1) :
    (∀ x : OL, red_OE ⟨incl x, hincl_OE x⟩ = 0 ↔ πL ∣ x) ∧
    (∀ x : OL, ∃ a : kd, red_OE ⟨incl x, hincl_OE x⟩ = red_OE ⟨incl (e (PowerSeries.C a)), hincl_OE _⟩) := by
  have hmem_v : ∀ x : E, x ∈ OE → Valued.v (R := E) x ≤ 1 := fun x hx => by
    change x ∈ (Valued.v (R := E)).valuationSubring; rwa [← hval_OE]
  have hunit_v : ∀ u : OLˣ, Valued.v (R := E) (incl u.val) = 1 := fun u => by
    have h1 : Valued.v (R := E) (incl u.val * incl u.inv) = 1 := by
      rw [← map_mul, show u.val * u.inv = 1 from u.mul_inv, map_one, map_one]
    rw [map_mul] at h1
    have hu_le : Valued.v (R := E) (incl u.val) ≤ 1 := hmem_v _ (hincl_OE u.val)
    have hui_le : Valued.v (R := E) (incl u.inv) ≤ 1 := hmem_v _ (hincl_OE u.inv)
    exact le_antisymm hu_le (by
      by_contra hlt; push Not at hlt
      exact ne_of_lt ((mul_le_mul' le_rfl hui_le).trans_lt (by simpa using hlt)) h1)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hred_OE_ker]; constructor
    · intro hlt
      by_cases hx0 : x = 0
      · exact hx0 ▸ dvd_zero _
      · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπL
        cases k with
        | zero =>
          exfalso; rw [hu, pow_zero, mul_one, hunit_v u] at hlt; exact lt_irrefl 1 hlt
        | succ k => exact ⟨u.val * πL ^ k, by rw [hu, pow_succ]; ring⟩
    · rintro ⟨r, rfl⟩
      change Valued.v (R := E) (incl (πL * r)) < 1
      rw [map_mul, map_mul]
      exact (mul_le_mul' le_rfl (hmem_v _ (hincl_OE r))).trans_lt (by simpa using hπL_lt)
  · let g := e.symm x
    refine ⟨g.coeff 0, ?_⟩
    have hg : g = PowerSeries.C (g.coeff 0) + PowerSeries.X * PowerSeries.mk (fun n => g.coeff (n + 1)) := by
      ext n; cases n with
      | zero => simp
      | succ n => simp [PowerSeries.coeff_succ_X_mul]
    have hx_eq : x = e (PowerSeries.C (g.coeff 0)) + πL * e (PowerSeries.mk fun n => g.coeff (n + 1)) := by
      calc x = e g := (e.apply_symm_apply x).symm
        _ = e (PowerSeries.C (g.coeff 0)) + e PowerSeries.X * e (PowerSeries.mk fun n => g.coeff (n + 1)) := by
            conv_lhs => rw [hg]; rw [map_add, map_mul]
        _ = _ := by rw [heX]
    have hOE_eq : (⟨incl x, hincl_OE x⟩ : OE) =
        ⟨incl (e (PowerSeries.C (g.coeff 0))), hincl_OE _⟩ +
        ⟨incl πL, hincl_OE πL⟩ * ⟨incl (e (PowerSeries.mk fun n => g.coeff (n + 1))), hincl_OE _⟩ :=
      Subtype.ext (by change incl x = _; rw [hx_eq, map_add, map_mul]; rfl)
    rw [hOE_eq, map_add, map_mul, (hred_OE_ker ⟨incl πL, hincl_OE πL⟩).mpr hπL_lt, zero_mul, add_zero]

private lemma ol_props_of_eq {E : Type} [Field E] {OE : ValuationSubring E}
    (S₁ S₂ : Subfield E) (h : S₁ = S₂)
    (h1 : IsDiscreteValuationRing (OE.comap S₁.subtype))
    (h2 : IsAdicComplete (maximalIdeal (OE.comap S₁.subtype)) (OE.comap S₁.subtype)) :
    IsDiscreteValuationRing (OE.comap S₂.subtype) ∧
    IsAdicComplete (maximalIdeal (OE.comap S₂.subtype)) (OE.comap S₂.subtype) := by
  subst h; exact ⟨h1, h2⟩

lemma dvr_of_subfield_eq {E : Type} [Field E] {OE : ValuationSubring E}
    (S₁ S₂ : Subfield E) (h : S₁ = S₂)
    (h1 : IsDiscreteValuationRing (OE.comap S₁.subtype)) :
    IsDiscreteValuationRing (OE.comap S₂.subtype) := by
  subst h; exact h1

/-- Helper: lift `hOL_data` from `complete_dvr_and_ol_ps_ext` into the exact shape required
by `TorusLiftG.lift_torus_to_all`. -/
lemma mk_hOL_data {p t : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    {D : Subfield E} {OE : ValuationSubring E}
    {π : OE.comap D.subtype}
    (hOL_ext : ∀ (d : ℕ), 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        Nat.card (ResidueField OL) = q ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0))
    (d : ℕ) (hd : 0 < d) :
    let q := p ^ t
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let O := OE.comap D.subtype
    let j : O →+* OL := mkHomJ D.subtype OE O.toSubring rfl (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x}) (fun _ h => Or.inl h)
    ∃ (e : PowerSeries (finSubfieldA E p (t * d)) ≃+* OL)
      (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL),
      Irreducible (j π) ∧
      IsDiscreteValuationRing OL ∧
      IsAdicComplete (maximalIdeal OL) OL ∧
      (∀ z : finSubfieldA E p (t * d), (e (PowerSeries.C z)).val.val = z.1) ∧
      e PowerSeries.X = j π ∧
      (∀ x : L, ∃ c : ι_b → D,
        x.val = ∑ i : ι_b, D.subtype (c i) * (b i).val.val ∧
        (x.val ∈ OE ↔ ∀ i : ι_b, D.subtype (c i) ∈ OE)) ∧
      (∀ c : ι_b → D, ∑ i : ι_b, D.subtype (c i) * (b i).val.val = 0 → ∀ i, c i = 0) := by
  intro q L OL O j
  obtain ⟨kd, e0, πL, ι_b, hfin, b, hkd, hπL_eq, hπL_irr, hdvr, hcomp, _, heC, heX, _, hcoord, hli⟩ :=
    hOL_ext d hd
  have heq_kd : kd = finSubfieldA E p (t * d) := subfield_eq_finSubfieldA hkd
  let ekd : finSubfieldA E p (t * d) ≃+* kd :=
    { toFun := fun x => ⟨x.1, heq_kd ▸ x.2⟩
      invFun := fun x => ⟨x.1, heq_kd ▸ x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let e : PowerSeries (finSubfieldA E p (t * d)) ≃+* OL :=
    (psMapEquiv ekd).trans e0
  have hj_eq : ∀ x : O, j x = ((Subfield.inclusion (show D ≤ L from fun _ hx =>
      Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp O.subtype
        |>.codRestrict OL (fun y => y.2)) x := fun _ => Subtype.ext (Subtype.ext rfl)
  refine ⟨e, ι_b, hfin, b, ?_, hdvr, hcomp, ?_, ?_, hcoord, hli⟩
  · rwa [hj_eq π, ← hπL_eq]
  · intro z
    change (e0 (PowerSeries.map ekd.toRingHom (PowerSeries.C z))).val.val = z.1
    rw [PowerSeries.map_C]; exact heC (ekd z)
  · change e0 (PowerSeries.map ekd.toRingHom PowerSeries.X) = j π
    rw [PowerSeries.map_X, heX, hπL_eq, hj_eq π]

private lemma subfield_comap_equiv_symm_val {E : Type} [Field E] {OE : ValuationSubring E}
    {S₁ S₂ : Subfield E} (h : S₁ = S₂) (x : OE.comap S₂.subtype) :
    ((({ toFun := fun y : OE.comap S₁.subtype => (⟨⟨y.val.val, h ▸ y.val.2⟩, y.2⟩ : OE.comap S₂.subtype)
         invFun := fun y : OE.comap S₂.subtype => (⟨⟨y.val.val, h.symm ▸ y.val.2⟩, y.2⟩ : OE.comap S₁.subtype)
         left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
         right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
         map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
         map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) } :
      OE.comap S₁.subtype ≃+* OE.comap S₂.subtype).symm x)).val.val = x.val.val := by
  subst h; rfl

/-- Power-series compatibility between `L₀` (degree `d₀`) and `L'` (degree `d₀ * d'`),
plus an `OL₀`-basis `(ι_b, b)` of `OL'` satisfying `hcoord` and `hli`! -/
lemma ol_basis_subext {p t d₀ d' : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₀ : 0 < d₀) (hd' : 0 < d')
    {E Γ₀ : Type} [Field E] [CharP E p] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    {D : Subfield E} {OE : ValuationSubring E}
    {π : OE.comap D.subtype}
    (hOL_ext : ∀ (d : ℕ), 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        Nat.card (ResidueField OL) = q ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0))
    (hval_OE : OE = (Valued.v (R := E)).valuationSubring) :
    let q := p ^ t
    let q₀ := p ^ (t * d₀)
    let L₀ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₀) = x})
    let OL₀ := OE.comap L₀.subtype
    let L' := Subfield.closure (Set.range L₀.subtype ∪ {x : E | x ^ (q₀ ^ d') = x})
    let OL' := OE.comap L'.subtype
    let L_tot := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ (d₀ * d')) = x})
    let hL_eq : L' = L_tot := by
      apply le_antisymm
      · refine Subfield.closure_le.mpr ?_
        rintro x (⟨y, rfl⟩ | hx)
        · refine Subfield.closure_le.mpr ?_ y.2
          rintro z (⟨w, rfl⟩ | hz)
          · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
          · exact Subfield.subset_closure (Or.inr (pow_q_dvd_eq_self ⟨d', rfl⟩ hz))
        · exact Subfield.subset_closure (Or.inr (by
            change x ^ (q ^ (d₀ * d')) = x; rwa [show q ^ (d₀ * d') = q₀ ^ d' by simp [q, q₀, pow_mul]]))
      · refine Subfield.closure_le.mpr ?_
        rintro x (⟨y, rfl⟩ | hx)
        · exact Subfield.subset_closure (Or.inl ⟨⟨y.val, Subfield.subset_closure (Or.inl ⟨y, rfl⟩)⟩, rfl⟩)
        · exact Subfield.subset_closure (Or.inr (by
            change x ^ (q₀ ^ d') = x; rwa [show q₀ ^ d' = q ^ (d₀ * d') by simp [q, q₀, pow_mul]]))
    let hL₀_L' : L₀ ≤ L' := fun x hx => Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
    let j' : OL₀ →+* OL' :=
      ((Subfield.inclusion hL₀_L').comp OL₀.subtype).codRestrict OL' (fun x => x.2)
    let π₀ : OL₀ := ⟨⟨π.val.val, Subfield.subset_closure (Or.inl ⟨π.val, rfl⟩)⟩, π.2⟩
    ∃ (e' : PowerSeries (finSubfieldA E p ((t * d₀) * d')) ≃+* OL')
      (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL'),
      Irreducible (j' π₀) ∧
      IsDiscreteValuationRing OL' ∧
      IsAdicComplete (maximalIdeal OL') OL' ∧
      (∀ z : finSubfieldA E p ((t * d₀) * d'), (e' (PowerSeries.C z)).val.val = z.1) ∧
      e' PowerSeries.X = j' π₀ ∧
      (∀ x : L', ∃ c : ι_b → L₀,
        x.val = ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val ∧
        (x.val ∈ OE ↔ ∀ i : ι_b, L₀.subtype (c i) ∈ OE)) ∧
      (∀ c : ι_b → L₀, ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val = 0 → ∀ i, c i = 0) := by
  classical
  intro q q₀ L₀ OL₀ L' OL' L_tot hL_eq hL₀_L' j' π₀
  have hmul_pos : 0 < d₀ * d' := Nat.mul_pos hd₀ hd'
  obtain ⟨e₀, _, _, _, _, _, _, heC₀, heX₀, _, _⟩ := mk_hOL_data hOL_ext d₀ hd₀
  obtain ⟨e_tot, _, _, _, hπ_tot_irr, hdvr_tot, hcomp_tot, heC_tot, heX_tot, _, _⟩ :=
    mk_hOL_data hOL_ext (d₀ * d') hmul_pos
  let heq_e : OL' ≃+* OE.comap L_tot.subtype :=
    { toFun := fun x => ⟨⟨x.val.val, hL_eq ▸ x.val.2⟩, x.2⟩
      invFun := fun x => ⟨⟨x.val.val, hL_eq.symm ▸ x.val.2⟩, x.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  let ekd : finSubfieldA E p ((t * d₀) * d') ≃+* finSubfieldA E p (t * (d₀ * d')) :=
    { toFun := fun z => ⟨z.1, by rw [← mul_assoc]; exact z.2⟩
      invFun := fun z => ⟨z.1, by rw [mul_assoc]; exact z.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let e' : PowerSeries (finSubfieldA E p ((t * d₀) * d')) ≃+* OL' :=
    ((psMapEquiv ekd).trans e_tot).trans heq_e.symm
  have hπ'_eq : heq_e.symm (mkHomJ D.subtype OE (OE.comap D.subtype).toSubring rfl
      (Set.range D.subtype ∪ {x : E | x ^ (q ^ (d₀ * d')) = x}) (fun _ h => Or.inl h) π) = j' π₀ := by
    apply Subtype.ext; apply Subtype.ext
    exact subfield_comap_equiv_symm_val hL_eq _
  have hπ'_irr : Irreducible (j' π₀) := hπ'_eq ▸ (MulEquiv.irreducible_iff heq_e.symm.toMulEquiv).mpr hπ_tot_irr
  have ⟨hdvr', hcomp'⟩ := ol_props_of_eq L_tot L' hL_eq.symm hdvr_tot hcomp_tot
  haveI : IsDiscreteValuationRing OL' := hdvr'
  have heC' : ∀ z : finSubfieldA E p ((t * d₀) * d'), (e' (PowerSeries.C z)).val.val = z.1 := fun z => by
    have h1 : (e' (PowerSeries.C z)).val.val = (e_tot (PowerSeries.map ekd.toRingHom (PowerSeries.C z))).val.val :=
      subfield_comap_equiv_symm_val hL_eq _
    rw [h1, PowerSeries.map_C]; exact heC_tot (ekd z)
  have heX' : e' PowerSeries.X = j' π₀ := by
    change heq_e.symm (e_tot (PowerSeries.map ekd.toRingHom PowerSeries.X)) = j' π₀
    rw [PowerSeries.map_X, heX_tot, hπ'_eq]
  -- Build `ι_k : kd₀ →+* kd'` and prove `e' (PowerSeries.map ι_k f) = j' (e₀ f)`!
  let kd₀ := finSubfieldA E p (t * d₀)
  let kd' := finSubfieldA E p ((t * d₀) * d')
  let ι_k : kd₀ →+* kd' :=
    { toFun := fun z => ⟨z.1, by
        have h1 : z.1 ^ (q₀ ^ d') = z.1 := by
          have : ∀ k : ℕ, 0 < k → z.1 ^ (q₀ ^ k) = z.1 := fun k hk => by
            induction k with
            | zero => omega
            | succ k ih =>
              cases k with
              | zero => rw [zero_add, pow_one]; exact z.2
              | succ k =>
                rw [pow_succ, pow_mul, ih (Nat.succ_pos k)]; exact z.2
          exact this d' hd'
        rwa [show q₀ ^ d' = p ^ ((t * d₀) * d') by simp [q₀, pow_mul]] at h1⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hps_compat : ∀ f : PowerSeries kd₀, e' (PowerSeries.map ι_k f) = j' (e₀ f) := by
    have hdvd_all : ∀ (N : ℕ) (f : PowerSeries kd₀), j' π₀ ^ N ∣ e' (PowerSeries.map ι_k f) - j' (e₀ f) := by
      intro N; induction N with
      | zero => intro f; simp
      | succ N ih =>
        intro f
        let g : PowerSeries kd₀ := PowerSeries.mk fun n => f.coeff (n + 1)
        have hf_eq : f = PowerSeries.C (f.coeff 0) + PowerSeries.X * g := by
          ext n; cases n with
          | zero => simp
          | succ n => simp [g, PowerSeries.coeff_succ_X_mul]
        have hC_eq : e' (PowerSeries.C (ι_k (f.coeff 0))) = j' (e₀ (PowerSeries.C (f.coeff 0))) := by
          apply Subtype.ext; apply Subtype.ext
          rw [heC']; exact (heC₀ (f.coeff 0)).symm
        have hX_eq : e' PowerSeries.X = j' (e₀ PowerSeries.X) := by
          rw [heX', heX₀]; exact Subtype.ext (Subtype.ext rfl)
        have hdiff : e' (PowerSeries.map ι_k f) - j' (e₀ f) =
            j' π₀ * (e' (PowerSeries.map ι_k g) - j' (e₀ g)) := by
          conv_lhs => rw [hf_eq]
          simp only [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, hC_eq, heX', heX₀]
          have hπ_j : j' (mkHomJ D.subtype OE (OE.comap D.subtype).toSubring rfl
              (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₀) = x}) (fun _ h => Or.inl h) π) = j' π₀ :=
            Subtype.ext (Subtype.ext rfl)
          rw [hπ_j]; ring
        rw [hdiff, pow_succ']
        exact mul_dvd_mul_left (j' π₀) (ih g)
    intro f; apply sub_eq_zero.mp; by_contra hne
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ'_irr
    obtain ⟨w, hw⟩ := hdvd_all (k + 1) f
    have h1 : j' π₀ ^ k * (u.val : OL') = j' π₀ ^ k * (j' π₀ * w) := by
      calc j' π₀ ^ k * (u.val : OL') = (u.val : OL') * j' π₀ ^ k := mul_comm _ _
        _ = e' (PowerSeries.map ι_k f) - j' (e₀ f) := hu.symm
        _ = j' π₀ ^ (k + 1) * w := hw
        _ = j' π₀ ^ k * (j' π₀ * w) := by rw [pow_succ, mul_assoc]
    have h2 : (u.val : OL') = j' π₀ * w := mul_left_cancel₀ (pow_ne_zero k hπ'_irr.ne_zero) h1
    exact hπ'_irr.not_isUnit (isUnit_of_dvd_unit ⟨w, h2⟩ u.isUnit)
  -- Choose a finite `kd₀`-basis `b_k` of `kd'`, and set `b i := e' (PowerSeries.C (b_k i))`.
  letI : Algebra kd₀ kd' := ι_k.toAlgebra
  have hcard_kd' : Nat.card kd' = p ^ ((t * d₀) * d') :=
    card_finSubfieldA E p ((t * d₀) * d') (Nat.mul_pos (Nat.mul_pos ht hd₀) hd')
  haveI : Finite kd' := Nat.finite_of_card_ne_zero (by rw [hcard_kd']; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Module.Finite kd₀ kd' := Module.Finite.of_finite
  let ι_b : Type := Module.Basis.ofVectorSpaceIndex kd₀ kd'
  haveI : Fintype ι_b := Fintype.ofFinite ι_b
  let b_k : Module.Basis ι_b kd₀ kd' := Module.Basis.ofVectorSpace kd₀ kd'
  let b : ι_b → OL' := fun i => e' (PowerSeries.C (b_k i))
  have hπ₀_irr : Irreducible π₀ := (mk_hOL_data hOL_ext d₀ hd₀).choose_spec.choose_spec.choose_spec.choose_spec.1
  haveI : IsDiscreteValuationRing OL₀ := (mk_hOL_data hOL_ext d₀ hd₀).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  -- Helper: expand any `y : OL'` as `∑ i, j' (c i) * b i`.
  have hexpand_OL' : ∀ y : OL', ∃ c : ι_b → OL₀, y = ∑ i : ι_b, j' (c i) * b i := fun y => by
    let g : PowerSeries kd' := e'.symm y
    let f : ι_b → PowerSeries kd₀ := fun i => PowerSeries.mk fun n => b_k.repr (g.coeff n) i
    refine ⟨fun i => e₀ (f i), ?_⟩
    have hg_eq : g = ∑ i : ι_b, PowerSeries.map ι_k (f i) * PowerSeries.C (b_k i) := by
      ext n
      rw [map_sum (PowerSeries.coeff n)]
      have hR : ∑ i : ι_b, (PowerSeries.map ι_k (f i) * PowerSeries.C (b_k i)).coeff n =
          ∑ i : ι_b, (b_k.repr (g.coeff n) i) • b_k i :=
        Finset.sum_congr rfl fun i _ => by
          rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_mk, Algebra.smul_def]; rfl
      rw [hR]
      exact congrArg Subtype.val (b_k.sum_repr (g.coeff n)).symm
    calc y = e' g := (e'.apply_symm_apply y).symm
      _ = ∑ i : ι_b, e' (PowerSeries.map ι_k (f i)) * e' (PowerSeries.C (b_k i)) := by
          rw [hg_eq, map_sum]; exact Finset.sum_congr rfl fun i _ => map_mul e' _ _
      _ = ∑ i : ι_b, j' (e₀ (f i)) * b i :=
          Finset.sum_congr rfl fun i _ => by rw [hps_compat]
  -- Helper: `hli` over `L₀`!
  have hli : ∀ c : ι_b → L₀, ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val = 0 → ∀ i, c i = 0 := by
    intro c hsum
    by_contra hne; push Not at hne
    obtain ⟨i_ne, hi_ne⟩ := hne
    let S_ne : Finset ι_b := Finset.univ.filter fun i => c i ≠ 0
    have hS_ne : S_ne.Nonempty := ⟨i_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩⟩
    obtain ⟨i_max, hi_max_S, hi_max⟩ :=
      Finset.exists_max_image S_ne (fun i => Valued.v (R := E) (c i).val) hS_ne
    have hci_max : (c i_max).val ≠ 0 := fun h0 => (Finset.mem_filter.mp hi_max_S).2 (Subtype.ext h0)
    have hd_mem : ∀ i : ι_b, (c i / c i_max).val ∈ OE := fun i => by
      rw [hval_OE]; change Valued.v (R := E) ((c i).val / (c i_max).val) ≤ 1
      rw [map_div₀]
      by_cases hci : c i = 0
      · rw [show (c i).val = 0 from congrArg Subtype.val hci, map_zero, zero_div]; exact zero_le'
      · have hle := hi_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
        exact div_le_one_of_le₀ hle zero_le'
    let d : ι_b → OL₀ := fun i => ⟨c i / c i_max, hd_mem i⟩
    have hsum_d : ∑ i : ι_b, j' (d i) * b i = 0 := by
      apply Subtype.ext; apply Subtype.ext
      rw [show (∑ i : ι_b, j' (d i) * b i).val.val =
        ∑ i : ι_b, (j' (d i)).val.val * (b i).val.val from
        (map_sum (L'.subtype.comp OL'.subtype) _ _).trans
          (Finset.sum_congr rfl fun i _ => map_mul _ _ _)]
      have hdiv : ∑ i : ι_b, (c i).val / (c i_max).val * (b i).val.val = 0 := by
        calc ∑ i : ι_b, (c i).val / (c i_max).val * (b i).val.val
            = (c i_max).val⁻¹ * ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; change _ = _ * ((c i).val * _); ring
          _ = 0 := by rw [hsum, mul_zero]
      exact hdiv
    have h0_coeff : ∑ i : ι_b, ((e₀.symm (d i)).coeff 0) • b_k i = 0 := by
      have h := congrArg (fun z : OL' => (e'.symm z).coeff 0) hsum_d
      rw [map_zero, map_zero, map_sum, map_sum (PowerSeries.coeff 0)] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, show e'.symm (j' (d i)) = PowerSeries.map ι_k (e₀.symm (d i)) by
          apply e'.injective; rw [e'.apply_symm_apply, hps_compat, e₀.apply_symm_apply],
        show e'.symm (b i) = PowerSeries.C (b_k i) from e'.symm_apply_apply _,
        PowerSeries.coeff_mul_C, PowerSeries.coeff_map, Algebra.smul_def]; rfl
    have hdi_0 := Fintype.linearIndependent_iff.mp b_k.linearIndependent
      (fun i => (e₀.symm (d i)).coeff 0) h0_coeff i_max
    have hd_one : d i_max = 1 := Subtype.ext (div_self (Finset.mem_filter.mp hi_max_S).2)
    rw [hd_one, map_one, PowerSeries.coeff_zero_one] at hdi_0
    exact one_ne_zero hdi_0
  -- Prove `hcoord` over `L₀`!
  have hcoord : ∀ x : L', ∃ c : ι_b → L₀,
      x.val = ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b, L₀.subtype (c i) ∈ OE) := fun x => by
    have hex_k : ∃ k : ℕ, (j' π₀).val.val ^ k * x.val ∈ OE := by
      by_cases hmem : x.val ∈ OE
      · exact ⟨0, by simpa using hmem⟩
      · have hinv : x.val⁻¹ ∈ OE := by
          rw [hval_OE] at hmem ⊢; change Valued.v (R := E) x.val⁻¹ ≤ 1
          rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.mp hmem).le
        have hne : (⟨x⁻¹, hinv⟩ : OL') ≠ 0 := fun h0 => by
          have hx0 : x⁻¹ = 0 := congrArg Subtype.val h0
          have : x = 0 := inv_eq_zero.mp hx0
          rw [this] at hmem; exact hmem OE.zero_mem
        obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ'_irr
        refine ⟨k, ?_⟩
        have hval := congrArg (fun z : OL' => z.val.val) hu
        change x.val⁻¹ = u.val.val.val * (j' π₀).val.val ^ k at hval
        have hmul : (j' π₀).val.val ^ k * x.val = u.inv.val.val := by
          have hx0 : x.val ≠ 0 := fun h0 => hmem (h0 ▸ OE.zero_mem)
          have h1 : x.val⁻¹ * ((j' π₀).val.val ^ k * x.val) = x.val⁻¹ * u.inv.val.val := by
            rw [show x.val⁻¹ * ((j' π₀).val.val ^ k * x.val) = (j' π₀).val.val ^ k * (x.val⁻¹ * x.val) by ring,
              inv_mul_cancel₀ hx0, mul_one, hval,
              show u.val.val.val * (j' π₀).val.val ^ k * u.inv.val.val =
                (u.val.val.val * u.inv.val.val) * (j' π₀).val.val ^ k by ring,
              show u.val.val.val * u.inv.val.val = 1 from congrArg (fun z : OL' => z.val.val) u.mul_inv, one_mul]
          exact mul_left_cancel₀ (inv_ne_zero hx0) h1
        rw [hmul]; exact u.inv.2
    obtain ⟨k, hk⟩ := hex_k
    obtain ⟨c₀, hc₀⟩ := hexpand_OL' ⟨⟨(j' π₀).val.val ^ k * x.val, L'.mul_mem (L'.pow_mem (j' π₀).val.2 k) x.2⟩, hk⟩
    have hπ0_ne : π₀.val.val ≠ 0 := fun h0 => hπ'_irr.ne_zero (Subtype.ext (Subtype.ext h0))
    let c : ι_b → L₀ := fun i => (c₀ i).val / π₀.val ^ k
    have hx_eq : x.val = ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val := by
      have h1 := congrArg (fun z : OL' => z.val.val) hc₀
      change (j' π₀).val.val ^ k * x.val = (∑ i : ι_b, j' (c₀ i) * b i).val.val at h1
      rw [show (∑ i : ι_b, j' (c₀ i) * b i).val.val =
        ∑ i : ι_b, (c₀ i).val.val * (b i).val.val from
        (map_sum (L'.subtype.comp OL'.subtype) _ _).trans
          (Finset.sum_congr rfl fun i _ => map_mul _ _ _)] at h1
      have h2 := congrArg (fun z : E => (π₀.val.val ^ k)⁻¹ * z) h1
      rw [show (π₀.val.val ^ k)⁻¹ * ((j' π₀).val.val ^ k * x.val) = x.val by
        change (π₀.val.val ^ k)⁻¹ * (π₀.val.val ^ k * x.val) = x.val
        exact inv_mul_cancel_left₀ (pow_ne_zero k hπ0_ne) x.val, Finset.mul_sum] at h2
      refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
      change (π₀.val.val ^ k)⁻¹ * ((c₀ i).val.val * (b i).val.val) =
        ((c₀ i).val.val / π₀.val.val ^ k) * (b i).val.val
      rw [div_eq_mul_inv]; ring
    refine ⟨c, hx_eq, ?_, ?_⟩
    · intro hxOE
      obtain ⟨c₁, hc₁⟩ := hexpand_OL' ⟨x, hxOE⟩
      have hx₁ : x.val = ∑ i : ι_b, (c₁ i).val.val * (b i).val.val := by
        have h := congrArg (fun z : OL' => z.val.val) hc₁
        exact h.trans ((map_sum (L'.subtype.comp OL'.subtype) _ _).trans
          (Finset.sum_congr rfl fun i _ => map_mul _ _ _))
      have heq := hli (fun i => c i - (c₁ i).val) (by
        rw [show ∑ i : ι_b, L₀.subtype (c i - (c₁ i).val) * (b i).val.val =
            (∑ i : ι_b, L₀.subtype (c i) * (b i).val.val) -
            (∑ i : ι_b, (c₁ i).val.val * (b i).val.val) by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]; rfl]
        exact sub_eq_zero.mpr (hx_eq.symm.trans hx₁))
      intro i
      have hi : c i = (c₁ i).val := sub_eq_zero.mp (heq i)
      rw [hi]; exact (c₁ i).2
    · intro hcOE
      rw [hx_eq]
      exact sum_mem fun i _ => mul_mem (hcOE i) (b i).2
  exact ⟨e', ι_b, inferInstance, b, hπ'_irr, inferInstance, hcomp', heC', heX', hcoord, hli⟩

/-- Helper: given `unitEqs` over `O`, show they lie in `J`, and hence over `k` they lie in `fiber`. -/
lemma unitEqs_mem_J_and_fiber {D k : Type} [Field D] [Field k]
    {OE : ValuationSubring D} {m : ℕ} {H : Type}
    (ρ : H → (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) OE))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ OE.subtype (matPt (ρ x)) f = 0)
    (redO : OE →+* k) :
    (∀ q ∈ unitEqs OE m, q ∈ J) ∧
    (∀ q ∈ unitEqs k m, q ∈ Ideal.map (MvPolynomial.map redO) J) := by
  classical
  have hJ : ∀ q ∈ unitEqs OE m, q ∈ J := fun q hq => (hJ_iff q).mpr fun x => by
    have hmap : MvPolynomial.map OE.subtype q ∈ unitEqs D m := by
      simp only [unitEqs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · left; exact ⟨(i, j), by by_cases hij : i = j <;> simp [map_sub, map_sum, map_mul, hij]⟩
      · right; exact ⟨(i, j), by by_cases hij : i = j <;> simp [map_sub, map_sum, map_mul, hij]⟩
    rw [← eval_map]
    exact (mem_unitEqs_iff (matPt (ρ x))).mpr ⟨ρ x, rfl⟩ _ hmap
  refine ⟨hJ, fun q hq => ?_⟩
  simp only [unitEqs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
  · let qO : MvPolynomial (Bool × Fin m × Fin m) OE :=
      (∑ l : Fin m, X (true, i, l) * X (false, l, j)) - C (if i = j then 1 else 0)
    have hqO : qO ∈ unitEqs OE m := by
      simp only [unitEqs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨(i, j), rfl⟩
    have heq : MvPolynomial.map redO qO =
        (∑ l : Fin m, X (true, i, l) * X (false, l, j)) - C (if i = j then 1 else 0) := by
      by_cases hij : i = j <;> simp [qO, map_sub, map_sum, map_mul, hij]
    rw [← heq]; exact Ideal.mem_map_of_mem _ (hJ qO hqO)
  · let qO : MvPolynomial (Bool × Fin m × Fin m) OE :=
      (∑ l : Fin m, X (false, i, l) * X (true, l, j)) - C (if i = j then 1 else 0)
    have hqO : qO ∈ unitEqs OE m := by
      simp only [unitEqs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨(i, j), rfl⟩
    have heq : MvPolynomial.map redO qO =
        (∑ l : Fin m, X (false, i, l) * X (true, l, j)) - C (if i = j then 1 else 0) := by
      by_cases hij : i = j <;> simp [qO, map_sub, map_sum, map_mul, hij]
    rw [← heq]; exact Ideal.mem_map_of_mem _ (hJ qO hqO)

lemma mem_OE_of_pow_eq {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {E Γ₀ : Type} [Field E] [CharP E p] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    {x : E} (hx : x ^ (p ^ m) = x) :
    x ∈ (Valued.v (R := E)).valuationSubring := by
  change Valued.v (R := E) x ≤ 1
  by_contra hlt
  have hgt : 1 < Valued.v (R := E) x := not_le.mp hlt
  have hpow : Valued.v (R := E) x ^ (p ^ m) = Valued.v (R := E) x := by rw [← map_pow, hx]
  have h1 : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'
  have hlt2 : Valued.v (R := E) x < Valued.v (R := E) x ^ (p ^ m) := by
    calc Valued.v (R := E) x = Valued.v (R := E) x ^ 1 := (pow_one _).symm
      _ < Valued.v (R := E) x ^ (p ^ m) := pow_lt_pow_right₀ hgt h1
  exact ne_of_gt hlt2 hpow

lemma vanIdeal_eq_of_prime_fiber {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (hunit_fib : ∀ q ∈ unitEqs k m, q ∈ fiber) :
    vanIdeal R = fiber := by
  have hzero : MvPolynomial.zeroLocus k fiber = {x | ∃ y ∈ R, matPt y = x} := by
    ext x; constructor
    · intro hx
      obtain ⟨y, rfl⟩ := (mem_unitEqs_iff x).mp fun q hq => hx q (hunit_fib q hq)
      exact ⟨y, (hR_eq y).mpr fun f hf => hx f hf, rfl⟩
    · rintro ⟨y, hy, rfl⟩ f hf; exact (hR_eq y).mp hy f hf
  ext f; constructor
  · intro hf
    have hvan : f ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k fiber) := by
      rw [hzero]; rintro _ ⟨y, hy, rfl⟩; exact hf y hy
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
    exact (inferInstance : fiber.IsPrime).isRadical hvan
  · intro hf y hy; exact (hR_eq y).mp hy f hf

lemma conj_model_setup {D L₀ E k : Type}
    [Field D] [Field L₀] [Field E] [Field k] [IsAlgClosed k]
    {m : ℕ} {H : Type} [Monoid H]
    (OE : ValuationSubring E)
    (i_D_L₀ : D →+* L₀) (i_L₀_E : L₀ →+* E) (hi_L₀_E : Function.Injective i_L₀_E)
    (O : Subring D) (hO_eq : ∀ x : D, x ∈ O ↔ i_L₀_E (i_D_L₀ x) ∈ OE)
    (OL₀ : Subring L₀) (hOL₀_eq : ∀ x : L₀, x ∈ OL₀ ↔ i_L₀_E x ∈ OE)
    (j₀ : O →+* OL₀) (hj₀_val : ∀ x : O, (j₀ x).1 = i_D_L₀ x.1)
    {ι_b : Type} [Fintype ι_b] (b₀ : ι_b → OL₀)
    (hcoord₀ : ∀ x : L₀, ∃ c : ι_b → D,
      i_L₀_E x = ∑ i : ι_b, i_L₀_E (i_D_L₀ (c i)) * i_L₀_E (b₀ i).1 ∧
      (i_L₀_E x ∈ OE ↔ ∀ i : ι_b, i_L₀_E (i_D_L₀ (c i)) ∈ OE))
    (hli₀ : ∀ c : ι_b → D, ∑ i : ι_b, i_L₀_E (i_D_L₀ (c i)) * i_L₀_E (b₀ i).1 = 0 → ∀ i, c i = 0)
    (redO : O →+* k) (red₀ : OL₀ →+* k) (hred₀_j₀ : ∀ x : O, red₀ (j₀ x) = redO x)
    (b₂_OL₀ : (Matrix (Fin m) (Fin m) OL₀)ˣ) (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
    (hb₂_red : Units.map red₀.mapMatrix.toMonoidHom b₂_OL₀ = b₂_k)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (matPt (ρ x)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (hunit_fib : ∀ q ∈ unitEqs k m, q ∈ fiber)
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q ∈ J, eval₂ ((i_L₀_E.comp i_D_L₀).comp O.subtype) (matPt y) q = 0)
    (hG₂_dense : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ x : H, eval (fun z => (i_L₀_E.comp i_D_L₀) (matPt (ρ x) z)) f = 0) → f ∈ vanIdeal G₂') :
    let inclL₀ := i_L₀_E.comp OL₀.subtype
    let b₂_E := Units.map inclL₀.mapMatrix.toMonoidHom b₂_OL₀
    let G₂_0 := G₂'.map (MulAut.conj b₂_E⁻¹).toMonoidHom
    let b₂_L₀ := Units.map OL₀.subtype.mapMatrix.toMonoidHom b₂_OL₀
    let ρ₀ : H →* (Matrix (Fin m) (Fin m) L₀)ˣ :=
      (MulAut.conj b₂_L₀⁻¹).toMonoidHom.comp ((Units.map i_D_L₀.mapMatrix.toMonoidHom).comp ρ)
    let J₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₀) :=
      (Ideal.map (MvPolynomial.map j₀) J).map (conjPolyEquiv b₂_OL₀).toRingHom
    let fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) :=
      fiber.map (conjPolyEquiv b₂_k).toRingHom
    let R₂' := R.map (MulAut.conj b₂_k⁻¹).toMonoidHom
    fiber₀.IsPrime ∧
    (∀ f, f ∈ J₀ ↔ ∀ x : H, eval₂ OL₀.subtype (matPt (ρ₀ x)) f = 0) ∧
    fiber₀ = Ideal.map (MvPolynomial.map red₀) J₀ ∧
    (∀ g, g ∈ R₂' ↔ ∀ q ∈ fiber₀, eval (matPtL g) q = 0) ∧
    (∀ q ∈ unitEqs k m, q ∈ fiber₀) ∧
    (∀ g, g ∈ G₂_0 ↔ ∀ f ∈ J₀, eval₂ inclL₀ (matPtL g) f = 0) ∧
    (∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂_0, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => i_L₀_E (matPt (ρ₀ x) z)) f = 0) := by
  intro inclL₀ b₂_E G₂_0 b₂_L₀ ρ₀ J₀ fiber₀ R₂'
  have hfiber₀_comap : fiber₀ = fiber.comap (conjPolyEquiv b₂_k).symm.toRingHom := by
    ext p; constructor
    · intro hp
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv b₂_k).surjective).mp hp
      change (conjPolyEquiv b₂_k).symm (conjPolyEquiv b₂_k r) ∈ fiber
      rwa [(conjPolyEquiv b₂_k).symm_apply_apply]
    · intro hp
      exact (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv b₂_k).surjective).mpr
        ⟨_, hp, (conjPolyEquiv b₂_k).apply_symm_apply p⟩
  have hprime₀ : fiber₀.IsPrime := hfiber₀_comap ▸ Ideal.comap_isPrime (conjPolyEquiv b₂_k).symm.toRingHom fiber
  have hJ₀_iff : ∀ f, f ∈ J₀ ↔ ∀ x : H, eval₂ OL₀.subtype (matPt (ρ₀ x)) f = 0 := fun f => by
    constructor
    · intro hf x
      have hf' : conjPoly b₂_OL₀⁻¹ f ∈ Ideal.map (MvPolynomial.map j₀) J := by
        obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv b₂_OL₀).surjective).mp hf
        change conjPoly b₂_OL₀⁻¹ (conjPoly b₂_OL₀ g) ∈ _
        rw [conjPoly_comp, mul_inv_cancel, conjPoly_one]; exact hg
      have hev : eval₂ OL₀.subtype (matPt (ρ₀ x)) f =
          eval₂ OL₀.subtype (matPt (Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x))) (conjPoly b₂_OL₀⁻¹ f) := by
        have h1 := eval₂_conjPoly OL₀.subtype b₂_OL₀⁻¹ (Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x)) f
        have hmat : ICv.mp OL₀.subtype b₂_OL₀⁻¹ * Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x) *
            (ICv.mp OL₀.subtype b₂_OL₀⁻¹)⁻¹ = ρ₀ x := by
          apply Units.ext; apply Matrix.ext; intro a b; rfl
        rw [hmat] at h1; exact h1.symm
      rw [hev]
      refine Submodule.span_induction (p := fun a _ =>
          eval₂ OL₀.subtype (matPt (Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x))) a = 0)
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hf'
      rintro _ ⟨q, hq, rfl⟩
      rw [eval₂_map]
      have hhom := MvPolynomial.hom_eval₂ q O.subtype i_D_L₀ (matPt (ρ x))
      rw [show i_D_L₀.comp O.subtype = OL₀.subtype.comp j₀ from RingHom.ext fun z => (hj₀_val z).symm] at hhom
      have hpt : matPt (Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x)) = fun z => i_D_L₀ (matPt (ρ x) z) := by
        funext ⟨bl, i, j⟩; cases bl <;> rfl
      rw [hpt, ← hhom, (hJ_iff q).mp hq x, map_zero]
    · intro hf
      have hf' : conjPoly b₂_OL₀⁻¹ f ∈ Ideal.map (MvPolynomial.map j₀) J :=
        mem_map_J_of_vanish_OL i_D_L₀ i_L₀_E hi_L₀_E OE O hO_eq OL₀ hOL₀_eq j₀ hj₀_val
          b₀ hcoord₀ hli₀ (fun x => matPt (ρ x)) J hJ_iff (conjPoly b₂_OL₀⁻¹ f) (fun x => by
            have h1 := eval₂_conjPoly inclL₀ b₂_OL₀⁻¹
              (Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x)) f
            have hunit_eq : ICv.mp inclL₀ b₂_OL₀⁻¹ *
                Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) *
                (ICv.mp inclL₀ b₂_OL₀⁻¹)⁻¹ = Units.map i_L₀_E.mapMatrix.toMonoidHom (ρ₀ x) := by
              apply Units.ext; apply Matrix.ext; intro i j
              change ((Units.map inclL₀.mapMatrix.toMonoidHom b₂_OL₀⁻¹ *
                Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) *
                Units.map inclL₀.mapMatrix.toMonoidHom b₂_OL₀).val) i j =
                ((Units.map i_L₀_E.mapMatrix.toMonoidHom (b₂_L₀⁻¹ *
                  Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x) * b₂_L₀)).val) i j
              simp only [Units.val_mul, Matrix.mul_apply, map_mul]
              rfl
            have hpt : matPt (ICv.mp inclL₀ b₂_OL₀⁻¹ *
                Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) *
                (ICv.mp inclL₀ b₂_OL₀⁻¹)⁻¹) = fun z => i_L₀_E (matPt (ρ₀ x) z) := by
              rw [hunit_eq]; funext ⟨bl, i, j⟩; cases bl <;> rfl
            rw [hpt] at h1
            have hhom := MvPolynomial.hom_eval₂ f OL₀.subtype i_L₀_E (matPt (ρ₀ x))
            change eval₂ inclL₀ (fun z => i_L₀_E (i_D_L₀ (matPt (ρ x) z))) (conjPoly b₂_OL₀⁻¹ f) = 0
            rw [show (fun z => i_L₀_E (i_D_L₀ (matPt (ρ x) z))) =
              matPt (Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x)) from by funext ⟨bl, i, j⟩; cases bl <;> rfl,
              h1, ← hhom, hf x, map_zero])
      have hmem := Ideal.mem_map_of_mem (conjPolyEquiv b₂_OL₀).toRingHom hf'
      change conjPoly b₂_OL₀ (conjPoly b₂_OL₀⁻¹ f) ∈ J₀ at hmem
      rwa [conjPoly_comp, inv_mul_cancel, conjPoly_one] at hmem
  have hfiber₀_eq : fiber₀ = Ideal.map (MvPolynomial.map red₀) J₀ := by
    rw [show fiber₀ = fiber.map (conjPolyEquiv b₂_k).toRingHom from rfl,
      show J₀ = (Ideal.map (MvPolynomial.map j₀) J).map (conjPolyEquiv b₂_OL₀).toRingHom from rfl,
      hfiber_eq, Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1; apply RingHom.ext; intro q
    change conjPoly b₂_k (MvPolynomial.map redO q) = MvPolynomial.map red₀ (conjPoly b₂_OL₀ (MvPolynomial.map j₀ q))
    rw [map_conjPoly_eq, hb₂_red, MvPolynomial.map_map, show red₀.comp j₀ = redO from RingHom.ext hred₀_j₀]
  have hR₂'_cut : ∀ g, g ∈ R₂' ↔ ∀ q ∈ fiber₀, eval (matPtL g) q = 0 := fun g => by
    constructor
    · rintro ⟨y, hy, rfl⟩ q hq
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv b₂_k).surjective).mp hq
      change eval (matPt (b₂_k⁻¹ * y * b₂_k)) (conjPoly b₂_k r) = 0
      rw [show eval (matPt (b₂_k⁻¹ * y * b₂_k)) (conjPoly b₂_k r) =
        eval (matPt (b₂_k * (b₂_k⁻¹ * y * b₂_k) * b₂_k⁻¹)) r from eval₂_conjPoly (RingHom.id k) b₂_k _ r,
        show b₂_k * (b₂_k⁻¹ * y * b₂_k) * b₂_k⁻¹ = y by group]
      exact (hR_eq y).mp hy r hr
    · intro hg
      refine ⟨b₂_k * g * b₂_k⁻¹, (hR_eq _).mpr fun r hr => ?_,
        by change b₂_k⁻¹ * (b₂_k * g * b₂_k⁻¹) * b₂_k⁻¹⁻¹ = g; group⟩
      have h := hg (conjPoly b₂_k r) (Ideal.mem_map_of_mem _ hr)
      change eval (matPt g) (conjPoly b₂_k r) = 0 at h
      rwa [show eval (matPt g) (conjPoly b₂_k r) =
        eval (matPt (b₂_k * g * b₂_k⁻¹)) r from eval₂_conjPoly (RingHom.id k) b₂_k _ r] at h
  have hunit_fib₀ : ∀ q ∈ unitEqs k m, q ∈ fiber₀ := fun q hq => by
    apply (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv b₂_k).surjective).mpr
    refine ⟨conjPoly b₂_k⁻¹ q, ?_, by change conjPoly b₂_k (conjPoly b₂_k⁻¹ q) = q; rw [conjPoly_comp, inv_mul_cancel, conjPoly_one]⟩
    have hvan : ∀ y : (Matrix (Fin m) (Fin m) k)ˣ, eval (matPt y) (conjPoly b₂_k⁻¹ q) = 0 := fun y => by
      rw [show eval (matPt y) (conjPoly b₂_k⁻¹ q) =
        eval (matPt (b₂_k⁻¹ * y * b₂_k)) q from eval₂_conjPoly (RingHom.id k) b₂_k⁻¹ y q]
      exact (mem_unitEqs_iff _).mpr ⟨_, rfl⟩ q hq
    exact (vanIdeal_eq_of_prime_fiber R fiber hR_eq hunit_fib) ▸ (fun y _ => hvan y)
  have hG₂0_cut : ∀ g, g ∈ G₂_0 ↔ ∀ f ∈ J₀, eval₂ inclL₀ (matPtL g) f = 0 := fun g => by
    have hcomp_incl : inclL₀.comp j₀ = (i_L₀_E.comp i_D_L₀).comp O.subtype :=
      RingHom.ext fun z => congrArg i_L₀_E (hj₀_val z)
    constructor
    · rintro ⟨y, hy, rfl⟩ f hf
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv b₂_OL₀).surjective).mp hf
      change eval₂ inclL₀ (matPt (b₂_E⁻¹ * y * b₂_E)) (conjPoly b₂_OL₀ r) = 0
      rw [eval₂_conjPoly, show ICv.mp inclL₀ b₂_OL₀ * (b₂_E⁻¹ * y * b₂_E) * (ICv.mp inclL₀ b₂_OL₀)⁻¹ = y by
        change b₂_E * (b₂_E⁻¹ * y * b₂_E) * b₂_E⁻¹ = y; group]
      refine Submodule.span_induction (p := fun a _ => eval₂ inclL₀ (matPt y) a = 0)
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hr
      rintro _ ⟨q, hq, rfl⟩
      rw [eval₂_map, hcomp_incl]; exact (hG₂_cut y).mp hy q hq
    · intro hg
      refine ⟨b₂_E * g * b₂_E⁻¹, (hG₂_cut _).mpr fun q hq => ?_,
        by change b₂_E⁻¹ * (b₂_E * g * b₂_E⁻¹) * b₂_E⁻¹⁻¹ = g; group⟩
      have h := hg (conjPoly b₂_OL₀ (MvPolynomial.map j₀ q)) (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hq))
      change eval₂ inclL₀ (matPt g) (conjPoly b₂_OL₀ (MvPolynomial.map j₀ q)) = 0 at h
      rw [eval₂_conjPoly, eval₂_map, hcomp_incl] at h
      exact h
  have hJ₀_E_iff : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂_0, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => i_L₀_E (matPt (ρ₀ x) z)) f = 0 := fun f => by
    constructor
    · intro hf x
      have hx_mem : Units.map i_L₀_E.mapMatrix.toMonoidHom (ρ₀ x) ∈ G₂_0 :=
        (hG₂0_cut _).mpr fun q hq => by
          have h := (hJ₀_iff q).mp hq x
          have hhom := MvPolynomial.hom_eval₂ q OL₀.subtype i_L₀_E (matPt (ρ₀ x))
          have hpt : (fun z => i_L₀_E (matPt (ρ₀ x) z)) =
              matPtL (Units.map i_L₀_E.mapMatrix.toMonoidHom (ρ₀ x)) := by
            funext ⟨bl, i, j⟩; cases bl <;> rfl
          rw [hpt] at hhom; rw [← hhom, h, map_zero]
      have h := hf _ hx_mem
      have hpt : matPtL (Units.map i_L₀_E.mapMatrix.toMonoidHom (ρ₀ x)) =
          fun z => i_L₀_E (matPt (ρ₀ x) z) := by
        funext ⟨bl, i, j⟩; cases bl <;> rfl
      rwa [hpt] at h
    · intro hf g hg
      obtain ⟨y, hy, rfl⟩ := hg
      have h0 := hG₂_dense (conjPoly b₂_E⁻¹ f) (fun x => by
        have h := hf x
        have hunit_eq : b₂_E⁻¹ * Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) * b₂_E =
            Units.map i_L₀_E.mapMatrix.toMonoidHom (ρ₀ x) := by
          change b₂_E⁻¹ * Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) * b₂_E =
            Units.map i_L₀_E.mapMatrix.toMonoidHom (b₂_L₀⁻¹ * Units.map i_D_L₀.mapMatrix.toMonoidHom (ρ x) * b₂_L₀)
          simp only [map_mul, map_inv]
          rfl
        have hpt : (fun z => i_L₀_E (matPt (ρ₀ x) z)) =
            matPt (b₂_E⁻¹ * Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) * b₂_E) := by
          rw [hunit_eq]; funext ⟨bl, i, j⟩; cases bl <;> rfl
        rw [hpt] at h
        have h1 : eval (fun z => (i_L₀_E.comp i_D_L₀) (matPt (ρ x) z)) (conjPoly b₂_E⁻¹ f) =
            eval (matPt (b₂_E⁻¹ * Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x) * b₂_E)) f := by
          have hpt2 : (fun z => (i_L₀_E.comp i_D_L₀) (matPt (ρ x) z)) =
              matPt (Units.map (i_L₀_E.comp i_D_L₀).mapMatrix.toMonoidHom (ρ x)) := by
            funext ⟨bl, i, j⟩; cases bl <;> rfl
          rw [hpt2]; exact eval₂_conjPoly (RingHom.id E) b₂_E⁻¹ _ f
        exact h1.trans h) y hy
      change eval (matPt (b₂_E⁻¹ * y * b₂_E)) f = 0
      exact (eval₂_conjPoly (RingHom.id E) b₂_E⁻¹ y f).symm.trans h0
  exact ⟨hprime₀, hJ₀_iff, hfiber₀_eq, hR₂'_cut, hunit_fib₀, hG₂0_cut, hJ₀_E_iff⟩

lemma red_G2_conj_mem_R2'
    {E Γ₀ k : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [Field k]
    {m : ℕ} (D : Subfield E)
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (red_OE : OE →+* k)
    (red_OE' : (Valued.v (R := E)).valuationSubring →+* k)
    (hred_OE'_eq : ∀ x : (Valued.v (R := E)).valuationSubring, red_OE' x = red_OE ⟨x.val, by rw [hval_OE]; exact x.2⟩)
    (redO : OE.comap D.subtype →+* k)
    (hred_OE_O : ∀ x : OE.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = redO x)
    (L₁ : Subfield E)
    (u_c : (Matrix (Fin m) (Fin m) (OE.comap L₁.subtype))ˣ)
    (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
    (hu_c_red_v : ∀ i j, red_OE ⟨(u_c.val i j).val.val, (u_c.val i j).2⟩ = b₂_k.val i j)
    (hu_c_red_i : ∀ i j, red_OE ⟨(u_c.inv i j).val.val, (u_c.inv i j).2⟩ = b₂_k.inv i j)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q = 0)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (Units.map (L₁.subtype.comp (OE.comap L₁.subtype).subtype).mapMatrix.toMonoidHom u_c)⁻¹).toMonoidHom)
    (g : (Matrix (Fin m) (Fin m) E)ˣ) (hg : g ∈ G₂'')
    (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1)
    (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1) :
    matRedOE (Valued.v (R := E)) red_OE' g hle hlei ∈
      R.map (MulAut.conj b₂_k⁻¹).toMonoidHom := by
  let inclL₁ := L₁.subtype.comp (OE.comap L₁.subtype).subtype
  let g_k := matRedOE (Valued.v (R := E)) red_OE' g hle hlei
  let u_c_E := Units.map inclL₁.mapMatrix.toMonoidHom u_c
  have hconj_mem : u_c_E * g * u_c_E⁻¹ ∈ G₂' := by
    rw [hG₂''_eq] at hg; obtain ⟨y, hy, rfl⟩ := hg
    change u_c_E * (u_c_E⁻¹ * y * u_c_E) * u_c_E⁻¹ ∈ G₂'
    have : u_c_E * (u_c_E⁻¹ * y * u_c_E) * u_c_E⁻¹ = y := by group
    rwa [this]
  have hsum_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → E),
      (∀ i ∈ s, Valued.v (R := E) (f i) ≤ 1) → Valued.v (R := E) (∑ i ∈ s, f i) ≤ 1 := by
    intro ι _ s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Valued.v.map_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  refine ⟨b₂_k * g_k * b₂_k⁻¹, (hR_eq _).mpr fun f hf => ?_, by change b₂_k⁻¹ * (b₂_k * g_k * b₂_k⁻¹) * b₂_k⁻¹⁻¹ = g_k; group⟩
  rw [hfiber_eq] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
  rintro _ ⟨q, hq, rfl⟩
  have h0 := (hG₂_cut _).mp hconj_mem q hq
  have hu_v_le : ∀ i j, Valued.v (R := E) (u_c_E.val i j) ≤ 1 := fun i j => by
    change (u_c.val i j).val.val ∈ (Valued.v (R := E)).valuationSubring
    rw [← hval_OE]; exact (u_c.val i j).2
  have hu_i_le : ∀ i j, Valued.v (R := E) (u_c_E.inv i j) ≤ 1 := fun i j => by
    change (u_c.inv i j).val.val ∈ (Valued.v (R := E)).valuationSubring
    rw [← hval_OE]; exact (u_c.inv i j).2
  have hpt_le : ∀ z : Bool × Fin m × Fin m, matPt (u_c_E * g * u_c_E⁻¹) z ∈ OE := by
    rw [hval_OE]; rintro ⟨bl, i, j⟩; cases bl
    · have hinv : (u_c_E * g * u_c_E⁻¹).inv = u_c_E.val * g.inv * u_c_E.inv :=
        congrArg Units.val (show (u_c_E * g * u_c_E⁻¹)⁻¹ = u_c_E * g⁻¹ * u_c_E⁻¹ by group)
      change Valued.v (R := E) ((u_c_E * g * u_c_E⁻¹).inv i j) ≤ 1; rw [hinv]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact hsum_le _ _ fun b _ => hsum_le _ _ fun a _ => by
        rw [map_mul, map_mul]
        exact mul_le_one' (mul_le_one' (hu_v_le i a) (hlei a b)) (hu_i_le b j)
    · change Valued.v (R := E) ((u_c_E.val * g.val * u_c_E.inv) i j) ≤ 1
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact hsum_le _ _ fun b _ => hsum_le _ _ fun a _ => by
        rw [map_mul, map_mul]
        exact mul_le_one' (mul_le_one' (hu_v_le i a) (hle a b)) (hu_i_le b j)
  have hred_pt : ∀ z, red_OE ⟨matPt (u_c_E * g * u_c_E⁻¹) z, hpt_le z⟩ = matPt (b₂_k * g_k * b₂_k⁻¹) z := by
    rintro ⟨bl, i, j⟩; cases bl
    · have hinv : (u_c_E * g * u_c_E⁻¹).inv = u_c_E.val * g.inv * u_c_E.inv :=
        congrArg Units.val (show (u_c_E * g * u_c_E⁻¹)⁻¹ = u_c_E * g⁻¹ * u_c_E⁻¹ by group)
      have hinv_k : (b₂_k * g_k * b₂_k⁻¹).inv = b₂_k.val * g_k.inv * b₂_k.inv :=
        congrArg Units.val (show (b₂_k * g_k * b₂_k⁻¹)⁻¹ = b₂_k * g_k⁻¹ * b₂_k⁻¹ by group)
      change red_OE ⟨(u_c_E * g * u_c_E⁻¹).inv i j, _⟩ = (b₂_k * g_k * b₂_k⁻¹).inv i j
      rw [hinv_k]
      have heq_OE : (⟨(u_c_E * g * u_c_E⁻¹).inv i j, hpt_le (false, i, j)⟩ : OE) =
          ∑ b : Fin m, ∑ a : Fin m,
            (⟨(u_c.val i a).val.val, (u_c.val i a).2⟩ : OE) * ⟨g.inv a b, by rw [hval_OE]; exact hlei a b⟩ *
            ⟨(u_c.inv b j).val.val, (u_c.inv b j).2⟩ := Subtype.ext (by
        change (u_c_E * g * u_c_E⁻¹).inv i j = OE.subtype (∑ b : Fin m, ∑ a : Fin m, _)
        rw [hinv]
        simp only [Matrix.mul_apply, Finset.sum_mul, map_sum]
        rfl)
      rw [heq_OE, map_sum]; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, map_mul, hu_c_red_v i a, hu_c_red_i b j]
        exact congrArg (fun x => b₂_k.val i a * x * b₂_k.inv b j) (hred_OE'_eq ⟨g.inv a b, hlei a b⟩).symm
    · change red_OE ⟨(u_c_E.val * g.val * u_c_E.inv) i j, _⟩ = (b₂_k.val * g_k.val * b₂_k.inv) i j
      have heq_OE : (⟨(u_c_E.val * g.val * u_c_E.inv) i j, hpt_le (true, i, j)⟩ : OE) =
          ∑ b : Fin m, ∑ a : Fin m,
            (⟨(u_c.val i a).val.val, (u_c.val i a).2⟩ : OE) * ⟨g.val a b, by rw [hval_OE]; exact hle a b⟩ *
            ⟨(u_c.inv b j).val.val, (u_c.inv b j).2⟩ := Subtype.ext (by
        change (u_c_E.val * g.val * u_c_E.inv) i j = OE.subtype (∑ b : Fin m, ∑ a : Fin m, _)
        simp only [Matrix.mul_apply, Finset.sum_mul, map_sum]
        rfl)
      rw [heq_OE, map_sum]; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, map_mul, hu_c_red_v i a, hu_c_red_i b j]
        exact congrArg (fun x => b₂_k.val i a * x * b₂_k.inv b j) (hred_OE'_eq ⟨g.val a b, hle a b⟩).symm
  rw [eval_map]
  let iO_OE : OE.comap D.subtype →+* OE :=
    { toFun := fun x => ⟨x.val.val, x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hev0 : eval₂ iO_OE (fun z => ⟨matPt (u_c_E * g * u_c_E⁻¹) z, hpt_le z⟩) q = 0 :=
    Subtype.ext (by
      have h := MvPolynomial.hom_eval₂ q iO_OE OE.subtype
        (fun z => ⟨matPt (u_c_E * g * u_c_E⁻¹) z, hpt_le z⟩)
      exact (show OE.subtype (eval₂ iO_OE _ q) =
        eval₂ (OE.subtype.comp iO_OE) (matPt (u_c_E * g * u_c_E⁻¹)) q from h).trans h0)
  have hcomp := MvPolynomial.hom_eval₂ q iO_OE red_OE
    (fun z => ⟨matPt (u_c_E * g * u_c_E⁻¹) z, hpt_le z⟩)
  rw [show red_OE.comp iO_OE = redO from RingHom.ext hred_OE_O,
    show (fun z => red_OE ⟨matPt (u_c_E * g * u_c_E⁻¹) z, hpt_le z⟩) = matPt (b₂_k * g_k * b₂_k⁻¹) from
      funext hred_pt] at hcomp
  rw [← hcomp, hev0, map_zero]

lemma match_root_datum_step
    {p t m r₂ c d_sep d₁ : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₁_pos : 0 < d₁) (hd_sep_1 : d_sep ∣ d₁)
    {E Γ₀ k : Type} [Field E] [CharP E p] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [Field k] [CharP k p] [IsAlgClosed k]
    {OE : ValuationSubring E} (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    {D : Subfield E} (π : OE.comap D.subtype) (hπ0_lt : Valued.v (R := E) π.val.val < 1)
    (red_OE : OE →+* k) (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (red_OE' : (Valued.v (R := E)).valuationSubring →+* k)
    (hred_OE'_ker : ∀ x, red_OE' x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE'_surj : Function.Surjective red_OE')
    {L₁ : Subfield E} (hL₁_eq : L₁ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
    (e₁ : PowerSeries (finSubfieldA E p (t * d₁)) ≃+* OE.comap L₁.subtype)
    (π₁ : OE.comap L₁.subtype) (hπ₁_eq : π₁.val.val = π.val.val) (hπ₁_irr : Irreducible π₁)
    (hdvr₁ : IsDiscreteValuationRing (OE.comap L₁.subtype))
    (heC₁ : ∀ z : finSubfieldA E p (t * d₁), (e₁ (PowerSeries.C z)).val.val = z.1)
    (heX₁ : e₁ PowerSeries.X = π₁)
    (ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OE.comap L₁.subtype)
    (hι_val : ∀ z : finSubfieldA E p (t * d₁), (ι_kd₁_OL₁ z).val.val = z.1)
    (red₁ : OE.comap L₁.subtype →+* k)
    (hred₁_eq : ∀ x : OE.comap L₁.subtype, red₁ x = red_OE ⟨x.val.val, x.2⟩)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hw_sep : ∀ (ab cd : Fin m × Fin m),
      (∀ r : Fin r₂, (↑((p ^ t) ^ d_sep - 1) : ℤ) ∣ (w₂ ab.1 r - w₂ ab.2 r) - (w₂ cd.1 r - w₂ cd.2 r)) →
      w₂ ab.1 - w₂ ab.2 = w₂ cd.1 - w₂ cd.2)
    (hspan_w₂ : ∀ y : Fin r₂ → ℤ, ∃ e : Fin m → ℤ, ∀ a : Fin r₂, y a = ∑ i : Fin m, e i * w₂ i a)
    (G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (D₂ R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hD₂_data : RootS.Data D₂) (hR₂_data : RootS.Data R₂_pairs)
    (hM_G₂'' : PinBundle.Model G₂'' w₂ D₂)
    (hM_R : PinBundle.Model R₂' w₂ R₂_pairs)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype)))
    (hJ₂_OL_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂'', eval₂ (L₁.subtype.comp (OE.comap L₁.subtype).subtype) (matPtL g) f = 0)
    (hJ₂_E : vanIdeal G₂'' = Ideal.map (MvPolynomial.map (L₁.subtype.comp (OE.comap L₁.subtype).subtype)) J₂_OL)
    (hJ₂_OL_tf : ∀ f, C π₁ * f ∈ J₂_OL → f ∈ J₂_OL)
    (hunit_J₂_OL : ∀ q ∈ unitEqs (OE.comap L₁.subtype) m, q ∈ J₂_OL)
    (fiber' : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber'_eq : fiber' = Ideal.map (MvPolynomial.map red₁) J₂_OL)
    (hvan_R₂' : vanIdeal R₂' = fiber')
    (hred_G₂''_R₂' : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂'' →
      (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1) →
      (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1) →
      matRedOE (Valued.v (R := E)) red_OE' g hle hlei ∈ R₂')
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype))
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁)))
    (hg_mem_J₂ : ∀ i, g_OL i ∈ J₂_OL)
    (hD_span' : ∀ h ∈ fiber', ∃ M : ℕ,
      (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red₁ (g_OL i)))
    (hD_one' : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ≠ 0)
    (hjac_one' : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))).det ≠ 0) :
    D₂ = R₂_pairs := by
  classical
  let OL₁ := OE.comap L₁.subtype
  let inclL₁ := L₁.subtype.comp OL₁.subtype
  let q := p ^ t
  have hp : p.Prime := Fact.out
  letI : IsDiscreteValuationRing OL₁ := hdvr₁
  have hks := dvr_red_ker_and_surj hval_OE (finSubfieldA E p (t * d₁)).subtype inclL₁ (fun x => x.2)
    red_OE hred_OE_ker e₁ π₁ hπ₁_irr heC₁ heX₁ (by change Valued.v (R := E) π₁.val.val < 1; rwa [hπ₁_eq])
  have hred₁_ker : ∀ x : OL₁, red₁ x = 0 ↔ π₁ ∣ x := fun x => by rw [hred₁_eq x]; exact hks.1 x
  have hred₁_surj : ∀ z : OL₁, ∃ a : finSubfieldA E p (t * d₁), red₁ z = (red₁.comp ι_kd₁_OL₁) a := fun z => by
    obtain ⟨a, ha⟩ := hks.2 z
    refine ⟨a, (hred₁_eq z).trans (ha.trans ?_)⟩
    change red_OE ⟨(e₁ (PowerSeries.C a)).val.val, (e₁ (PowerSeries.C a)).2⟩ = red₁ (ι_kd₁_OL₁ a)
    rw [hred₁_eq (ι_kd₁_OL₁ a)]
    congr 1; exact Subtype.ext ((heC₁ a).trans (hι_val a).symm)
  let N : ℕ := q ^ d₁ - 1
  have hN_pos : 0 < N := Nat.sub_pos_of_lt (one_lt_pow₀ (one_lt_pow₀ hp.one_lt ht.ne') hd₁_pos.ne')
  have hN_cop : Nat.Coprime N p := by
    have : q ^ d₁ = p ^ (t * d₁) := by simp [q, pow_mul]
    rw [show N = p ^ (t * d₁) - 1 from by rw [← this]]
    exact Nat.Coprime.symm (by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hpos : 0 < p ^ (t * d₁) := pow_pos hp.pos _
      by_contra hne
      have hgt := Nat.gcd_dvd_left p (p ^ (t * d₁) - 1)
      have hgt2 := Nat.gcd_dvd_right p (p ^ (t * d₁) - 1)
      have hpr : Nat.gcd p (p ^ (t * d₁) - 1) = p := (hp.eq_one_or_self_of_dvd _ hgt).resolve_left hne
      rw [hpr] at hgt2
      have h3 := Nat.dvd_sub (dvd_pow_self p (Nat.mul_pos ht hd₁_pos).ne') hgt2
      rw [show p ^ (t * d₁) - (p ^ (t * d₁) - 1) = 1 by omega] at h3
      exact hp.not_dvd_one h3)
  have hN_unit : IsUnit (N : OL₁) := by
    by_contra hn
    have h0 : red₁ (N : OL₁) = 0 := by
      have hm : (N : OL₁) ∈ maximalIdeal OL₁ := (mem_maximalIdeal _).mpr hn
      rw [hπ₁_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
      exact (hred₁_ker _).mpr hm
    rw [map_natCast] at h0
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff k p N).mp h0
    exact hp.not_dvd_one (hN_cop.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
  haveI : Finite (finSubfieldA E p (t * d₁)) :=
    Nat.finite_of_card_ne_zero (by rw [card_finSubfieldA E p (t * d₁) (Nat.mul_pos ht hd₁_pos)]; exact pow_ne_zero _ hp.ne_zero)
  letI : Fintype (finSubfieldA E p (t * d₁)) := Fintype.ofFinite _
  obtain ⟨ζ_kd, hζ_kd_gen⟩ := IsCyclic.exists_generator (α := (finSubfieldA E p (t * d₁))ˣ)
  let ζ : OL₁ˣ := Units.map ι_kd₁_OL₁.toMonoidHom ζ_kd
  have hcard_u : Fintype.card (finSubfieldA E p (t * d₁))ˣ = N := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, card_finSubfieldA E p (t * d₁) (Nat.mul_pos ht hd₁_pos)]
    simp [N, q, pow_mul]
  have hζ_pow : ζ ^ N = 1 := by
    rw [← map_pow, show ζ_kd ^ N = 1 by rw [← hcard_u]; exact pow_card_eq_one, map_one]
  have hζ_res : ∀ s : ℕ, residue OL₁ (ζ.val ^ s) = 1 ↔ N ∣ s := fun s => by
    constructor
    · intro h1
      have h0 : red₁ (ζ.val ^ s - 1) = 0 := by
        have hm : ζ.val ^ s - 1 ∈ maximalIdeal OL₁ :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one]; exact sub_eq_zero.mpr h1)
        rw [hπ₁_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
        exact (hred₁_ker _).mpr hm
      rw [map_sub, map_one, map_pow, show red₁ ζ.val = (red₁.comp ι_kd₁_OL₁) ζ_kd.val from rfl,
        ← map_pow, sub_eq_zero] at h0
      have h1' : ζ_kd ^ s = 1 := Units.ext ((red₁.comp ι_kd₁_OL₁).injective (h0.trans (map_one _).symm))
      have hord : orderOf ζ_kd = N := by rw [orderOf_eq_card_of_forall_mem_zpowers hζ_kd_gen, Nat.card_eq_fintype_card, hcard_u]
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1'
    · rintro ⟨m', rfl⟩
      rw [pow_mul, show ζ.val ^ N = 1 from congrArg Units.val hζ_pow, one_pow, map_one]
  have hroots_eq : D₂.image Prod.fst = R₂_pairs.image Prod.fst :=
    same_root_weights hπ₁_irr inclL₁ (L₁.subtype_injective.comp OL₁.subtype_injective)
      red₁ hred₁_ker ι_kd₁_OL₁ (red₁.comp ι_kd₁_OL₁) (fun _ => rfl) hred₁_surj
      hN_pos hN_unit ζ hζ_pow hζ_res w₂
      (fun ab cd hab => hw_sep ab cd fun r =>
        dvd_trans (Int.natCast_dvd_natCast.mpr (pow_sub_one_dvd_pow_sub_one (pow_pos hp.pos t) hd_sep_1)) (hab r))
      G₂'' R₂' D₂ R₂_pairs hM_G₂'' hM_R J₂_OL hJ₂_OL_iff hJ₂_E hJ₂_OL_tf hunit_J₂_OL
      fiber' hfiber'_eq hvan_R₂'
      cols g_OL D_kd hg_mem_J₂ hD_span' hD_one' hjac_one'
  exact same_root_datum_eq (Valued.v (R := E)) red_OE' hred_OE'_ker hred_OE'_surj
    G₂'' R₂' w₂ hspan_w₂ D₂ R₂_pairs hD₂_data hR₂_data hM_G₂'' hM_R hroots_eq hred_G₂''_R₂'


end
end V4UMPA

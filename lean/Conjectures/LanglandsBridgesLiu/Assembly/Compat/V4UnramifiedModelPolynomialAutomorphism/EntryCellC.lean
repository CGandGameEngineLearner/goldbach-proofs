-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryCellC.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 097902f70d1ccf96f9207b83f64b8bc8d48dfd8bc41569a87db435caa9d298c0.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryCellB

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Helper: pick a positive multiple `d₂` of `d₁` such that `ι_E x` is fixed by `Frob^(t * d₂)`
for every `x` in a finite subset `S : Finset (AlgebraicClosure (ZMod p))`. -/
private lemma exists_mult_d_covering_K0 {p t d₁ : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₁ : 0 < d₁)
    {E : Type} [Field E] [CharP E p]
    (ι_E : AlgebraicClosure (ZMod p) →+* E) (S : Finset (AlgebraicClosure (ZMod p))) :
    ∃ d₂ : ℕ, 0 < d₂ ∧ d₁ ∣ d₂ ∧ ∀ x ∈ S, (ι_E x) ^ (p ^ (t * d₂)) = ι_E x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨d₁, hd₁, dvd_refl d₁, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a S _ ih =>
    obtain ⟨d, hd_pos, hd₁_d, hd_S⟩ := ih
    obtain ⟨da, hda_pos, hda⟩ := K0_mem_constClosure ht ι_E a
    let d' := Nat.lcm d da
    have hd'_pos : 0 < d' := Nat.lcm_pos hd_pos hda_pos
    have hd_d' : d ∣ d' := Nat.dvd_lcm_left d da
    have hda_d' : da ∣ d' := Nat.dvd_lcm_right d da
    refine ⟨d', hd'_pos, dvd_trans hd₁_d hd_d', fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · have h := pow_q_dvd_eq_self (q := p ^ t) (x := ι_E x) hda_d' (by rwa [← pow_mul])
      rwa [← pow_mul] at h
    · have h := pow_q_dvd_eq_self (q := p ^ t) (x := ι_E x) hd_d' (by rw [← pow_mul]; exact hd_S x hxS)
      rwa [← pow_mul] at h

/-- Helper: lift a `K₀`-matrix unit `(Matrix (Fin n) (Fin n) K₀)ˣ` into `(Matrix (Fin n) (Fin n) OL₂)ˣ`
when all entries of `.val` and `.inv` map into `kd₂ = finSubfieldA E p (t * d₂)`. -/
private lemma lift_K0_unit_to_OL {p t d₂ n : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₂ : 0 < d₂)
    {E Γ₀ : Type} [Field E] [CharP E p] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    {D L₂ : Subfield E} (hL₂_eq : L₂ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₂) = x}))
    (ι_E : AlgebraicClosure (ZMod p) →+* E)
    (b : (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (hpow : ∀ i j,
      (ι_E (b.val i j)) ^ (p ^ (t * d₂)) = ι_E (b.val i j) ∧
      (ι_E (b.inv i j)) ^ (p ^ (t * d₂)) = ι_E (b.inv i j)) :
    ∃ b_OL : (Matrix (Fin n) (Fin n) (OE.comap L₂.subtype))ˣ,
      um (L₂.subtype.comp (OE.comap L₂.subtype).subtype) b_OL = um ι_E b := by
  have hmem_L2 : ∀ x : E, x ^ (p ^ (t * d₂)) = x → x ∈ L₂ := fun x hx => by
    rw [hL₂_eq]; exact Subfield.subset_closure (Or.inr (by
      change x ^ ((p ^ t) ^ d₂) = x; rwa [show (p ^ t) ^ d₂ = p ^ (t * d₂) by rw [pow_mul]]))
  have hmem_OE : ∀ x : E, x ^ (p ^ (t * d₂)) = x → x ∈ OE := fun x hx => by
    rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₂) hx
  let Mv : Matrix (Fin n) (Fin n) (OE.comap L₂.subtype) :=
    Matrix.of fun i j => ⟨⟨ι_E (b.val i j), hmem_L2 _ (hpow i j).1⟩, hmem_OE _ (hpow i j).1⟩
  let Mi : Matrix (Fin n) (Fin n) (OE.comap L₂.subtype) :=
    Matrix.of fun i j => ⟨⟨ι_E (b.inv i j), hmem_L2 _ (hpow i j).2⟩, hmem_OE _ (hpow i j).2⟩
  have hmul1 : Mv * Mi = 1 := Matrix.ext fun i j => Subtype.ext (Subtype.ext (by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j)
      (show (um ι_E b).val * (um ι_E b).inv = 1 from (um ι_E b).val_inv)
    by_cases hij : i = j <;> simpa [Mv, Mi, Matrix.mul_apply, Matrix.one_apply, hij] using h))
  have hmul2 : Mi * Mv = 1 := Matrix.ext fun i j => Subtype.ext (Subtype.ext (by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j)
      (show (um ι_E b).inv * (um ι_E b).val = 1 from (um ι_E b).inv_val)
    by_cases hij : i = j <;> simpa [Mv, Mi, Matrix.mul_apply, Matrix.one_apply, hij] using h))
  exact ⟨⟨Mv, Mi, hmul1, hmul2⟩, Units.ext (Matrix.ext fun _ _ => rfl)⟩

/-- Helper: build a canonical `TorusChart` for `torUnit w` from `PinBundle.Model G w R`. -/
private lemma mk_torus_chart {K : Type} [Field K] {s r₂ : ℕ}
    {G : Subgroup (Matrix (Fin s) (Fin s) K)ˣ}
    {w : Fin s → Fin r₂ → ℤ} {R : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ))}
    (hM : PinBundle.Model G w R) :
    ∃ T : TorusChart r₂ G, ∀ t, (T.t t).val = torUnit w t := by
  classical
  let tHom : SplitPoints r₂ K →* (Matrix (Fin s) (Fin s) K)ˣ :=
    { toFun := fun t => torUnit w t
      map_one' := Units.ext (Matrix.ext fun i j => by
        by_cases h : i = j <;> simp [torUnit, diagUnit, h])
      map_mul' := fun a b => Units.ext (Matrix.ext fun i j => by
        by_cases h : i = j
        · subst h
          have hL : (torUnit w (a * b)).val i i = ((∏ l, (a l * b l) ^ w i l : Kˣ) : K) :=
            Matrix.diagonal_apply_eq _ i
          have hR : (torUnit w a * torUnit w b).val i i =
              (Matrix.diagonal (fun u => ((∏ l, a l ^ w u l : Kˣ) : K)) *
               Matrix.diagonal (fun u => ((∏ l, b l ^ w u l : Kˣ) : K))) i i := rfl
          rw [hL, hR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
            ← Units.val_mul, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun l _ => mul_zpow _ _ _
        · have hL : (torUnit w (a * b)).val i j = 0 := Matrix.diagonal_apply_ne _ h
          have hR : (torUnit w a * torUnit w b).val i j =
              (Matrix.diagonal (fun u => ((∏ l, a l ^ w u l : Kˣ) : K)) *
               Matrix.diagonal (fun u => ((∏ l, b l ^ w u l : Kˣ) : K))) i j := rfl
          rw [hL, hR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h]) }
  choose e_vec he_vec using fun l : Fin r₂ => hM.2.2.2.1 (Pi.single l 1)
  have hrecover : ∀ (t : SplitPoints r₂ K) (l : Fin r₂),
      ∏ i : Fin s, (∏ j : Fin r₂, t j ^ w i j) ^ e_vec l i = t l := fun t l => by
    have h1 : (∏ i : Fin s, (∏ j : Fin r₂, t j ^ w i j) ^ e_vec l i) =
        ∏ j : Fin r₂, t j ^ (∑ i : Fin s, e_vec l i * w i j) := by
      trans ∏ i : Fin s, ∏ j : Fin r₂, t j ^ (e_vec l i * w i j)
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hp : ∀ (u : Finset (Fin r₂)) (f : Fin r₂ → Kˣ) (z : ℤ), (∏ j ∈ u, f j) ^ z = ∏ j ∈ u, f j ^ z :=
          fun u f z => by induction u using Finset.induction_on with
          | empty => simp
          | insert j u hj ih => rw [Finset.prod_insert hj, mul_zpow, ih, Finset.prod_insert hj]
        rw [hp]; exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
      · rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ => by
          have hp2 : ∀ (u : Finset (Fin s)) (c : Kˣ) (g : Fin s → ℤ), ∏ i ∈ u, c ^ g i = c ^ ∑ i ∈ u, g i :=
            fun u c g => by induction u using Finset.induction_on with
            | empty => simp
            | insert i u hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
          exact hp2 Finset.univ (t j) _
    rw [h1]
    have h2 : (∏ j : Fin r₂, t j ^ (∑ i : Fin s, e_vec l i * w i j)) =
        ∏ j : Fin r₂, t j ^ ((Pi.single l (1 : ℤ) : Fin r₂ → ℤ) j) :=
      Finset.prod_congr rfl fun j _ => congrArg (fun z : ℤ => t j ^ z) (he_vec l j).symm
    rw [h2, Finset.prod_eq_single l (fun j _ hjl => by simp [Pi.single_eq_of_ne hjl])
      (fun hm => (hm (Finset.mem_univ l)).elim)]
    simp
  refine ⟨⟨tHom, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨g, hg, hge⟩ := hM.2.2.2.2.1 t
    have hgt : g = torUnit w t := Units.ext hge
    change torUnit w t ∈ G; rwa [← hgt]
  · intro a b hab
    funext l
    have ha := hrecover a l; have hb := hrecover b l
    rw [← ha, ← hb]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (torUnit w a).val i i = (torUnit w b).val i i :=
      congrArg (fun M : (Matrix (Fin s) (Fin s) K)ˣ => M.val i i) hab
    have hu : (∏ j : Fin r₂, a j ^ w i j : Kˣ) = ∏ j : Fin r₂, b j ^ w i j :=
      Units.ext (by simpa [torUnit, diagUnit] using hi)
    rw [hu]
  · intro i j
    by_cases h : i = j
    · subst h; exact ⟨{w i}, fun _ => 1, fun t => by simp [tHom, torUnit, diagUnit, wtEval]⟩
    · exact ⟨∅, 0, fun t => by simp [tHom, torUnit, diagUnit, Matrix.diagonal_apply_ne _ h]⟩
  · intro l
    refine ⟨∏ i : Fin s,
      if 0 ≤ e_vec l i then X (true, i, i) ^ (e_vec l i).toNat
      else X (false, i, i) ^ (-e_vec l i).toNat, fun t => ?_⟩
    rw [map_prod, ← congrArg Units.val (hrecover t l), show ((∏ i : Fin s, (∏ j : Fin r₂, t j ^ w i j) ^ e_vec l i : Kˣ) : K) =
      ∏ i : Fin s, (((∏ j : Fin r₂, t j ^ w i j) ^ e_vec l i : Kˣ) : K) from map_prod (Units.coeHom K) _ _]
    refine Finset.prod_congr rfl fun i _ => ?_
    set u : Kˣ := ∏ j : Fin r₂, t j ^ w i j
    have hu_t : (tHom t).val i i = (u : K) := by simp [tHom, torUnit, diagUnit, u]
    have hu_i : (tHom t).inv i i = (u : K)⁻¹ := by
      have hm : ((tHom t).val * (tHom t).inv) i i = (1 : Matrix (Fin s) (Fin s) K) i i :=
        congrArg (fun M : Matrix (Fin s) (Fin s) K => M i i) (tHom t).val_inv
      rw [show (tHom t).val = Matrix.diagonal (fun u => ((∏ j : Fin r₂, t j ^ w u j : Kˣ) : K)) from rfl,
        Matrix.diagonal_mul, Matrix.one_apply_eq] at hm
      exact eq_inv_of_mul_eq_one_right hm
    by_cases hn : 0 ≤ e_vec l i
    · simp only [hn, ite_true, map_pow, eval_X, hu_t]
      rw [← zpow_natCast (u : K), Int.toNat_of_nonneg hn, Units.val_zpow_eq_zpow_val]
    · rw [ite_eq_right hn, map_pow, eval_X]
      have hpos : 0 ≤ -e_vec l i := by omega
      have hinv : (if false = true then (tHom t).val i i else ((tHom t)⁻¹).val i i) = (u : K)⁻¹ := hu_i
      rw [show (if false = true then _ else _) = (u : K)⁻¹ from hinv,
        ← zpow_natCast ((u : K)⁻¹), Int.toNat_of_nonneg hpos,
        inv_zpow, ← zpow_neg, neg_neg, Units.val_zpow_eq_zpow_val]
  · rintro g hg hcomm
    obtain ⟨t, ht⟩ := hM.2.2.2.2.2.1 g hg (fun t => congrArg Units.val (hcomm t))
    exact ⟨t, Units.ext ht.symm⟩

/-- Helper: transport `vanIdeal`, torus, root units, and `PinDense.density` from `G₁ ≤ GL_n(K₀)`
along a field isomorphism `e : K₀ ≃+* k`. -/
private lemma transport_G1_to_k {K₀ k : Type} [Field K₀] [IsAlgClosed K₀] [Field k] [IsAlgClosed k]
    {n r K : ℕ} (e : K₀ ≃+* k)
    (G₁ : Subgroup (Matrix (Fin n) (Fin n) K₀)ˣ)
    (w₁ : Fin n → Fin r → ℤ)
    (R : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hM₁ : PinBundle.Model G₁ w₁ R)
    {T₁ : TorusChart r G₁} (ht₁ : ∀ t, (T₁.t t).val = torUnit w₁ t)
    {H : (Fin r → ℤ) →+ ℤ} (hreg₁ : ∀ x, Positive T₁ G₁ x → H x ≠ 0)
    {Δ : Finset (Fin r → ℤ)} (he₁ : ∀ x, x ∈ Δ ↔ FL.extreme (PinHeight.chamber T₁ H) x)
    {β : (Fin r → ℤ) → (Fin r → ℤ)} {p₁ : (Fin r → ℤ) → Matrix (Fin n) (Fin n) K₀}
    {U₁ V₁ : (Fin r → ℤ) → K₀ → G₁}
    (hFP₁ : ∀ x ∈ Δ, PinFlag.FullPair T₁ w₁ x (β x) (p₁ x) (U₁ x) (V₁ x))
    (eΔ : Fin K ≃ Δ)
    (pU₁ pV₁ : Fin K → (Matrix (Fin n) (Fin n) (Polynomial K₀))ˣ)
    (hpU₁ : ∀ c (x : K₀), evalPolyUnit (RingHom.id K₀) (pU₁ c) x = (U₁ (eΔ c).1 x).val)
    (hpV₁ : ∀ c (x : K₀), evalPolyUnit (RingHom.id K₀) (pV₁ c) x = (V₁ (eΔ c).1 x).val) :
    let G₁_k := G₁.map (Units.map e.toRingHom.mapMatrix.toMonoidHom)
    vanIdeal G₁_k = Ideal.map (MvPolynomial.map e.toRingHom) (vanIdeal G₁) ∧
    (∀ s : Fin r → kˣ, torUnit w₁ s ∈ G₁_k) ∧
    (∀ c (x : k), evalPolyUnit e.toRingHom (pU₁ c) x ∈ G₁_k) ∧
    (∀ c (x : k), evalPolyUnit e.toRingHom (pV₁ c) x ∈ G₁_k) ∧
    (∀ c, evalPolyUnit e.toRingHom (pU₁ c) 0 = 1) ∧
    (∀ c, evalPolyUnit e.toRingHom (pV₁ c) 0 = 1) ∧
    (∀ c (x : k), (evalPolyUnit e.toRingHom (pU₁ c) x)⁻¹ = evalPolyUnit e.toRingHom (pU₁ c) (-x)) ∧
    (∀ c (x : k), (evalPolyUnit e.toRingHom (pV₁ c) x)⁻¹ = evalPolyUnit e.toRingHom (pV₁ c) (-x)) ∧
    (∀ q : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₁ s} ∪
         {g | ∃ c x, g = evalPolyUnit e.toRingHom (pU₁ c) x ∨ g = evalPolyUnit e.toRingHom (pV₁ c) x}),
        eval (matPt g) q = 0) → q ∈ vanIdeal G₁_k) := by
  intro G₁_k
  have he_pt : ∀ (g : (Matrix (Fin n) (Fin n) K₀)ˣ) (i : Bool × Fin n × Fin n),
      matPt (um e.toRingHom g) i = e (matPt g i) := fun g ⟨bl, i, j⟩ => by cases bl <;> rfl
  have he_ev : ∀ (q : MvPolynomial (Bool × Fin n × Fin n) K₀) (g : (Matrix (Fin n) (Fin n) K₀)ˣ),
      eval (matPt (um e.toRingHom g)) (MvPolynomial.map e.toRingHom q) = e (eval (matPt g) q) := fun q g => by
    rw [eval_map, show matPt (um e.toRingHom g) = fun i => e (matPt g i) from funext (he_pt g)]
    exact (MvPolynomial.hom_eval₂ q (RingHom.id K₀) e.toRingHom (matPt g)).symm
  have he_tor : ∀ s : Fin r → K₀ˣ, um e.toRingHom (torUnit w₁ s) = torUnit w₁ (fun a => Units.map e.toMonoidHom (s a)) :=
    fun s => Units.ext (Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij
        change e ((Matrix.diagonal (fun u => ((∏ a, s a ^ w₁ u a : K₀ˣ) : K₀))) i i) =
          (Matrix.diagonal (fun u => ((∏ a, Units.map e.toMonoidHom (s a) ^ w₁ u a : kˣ) : k))) i i
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
            show (((∏ a, s a ^ w₁ i a : K₀ˣ)) : K₀) = ∏ a, ((s a ^ w₁ i a : K₀ˣ) : K₀) from
              map_prod (Units.coeHom K₀) _ _,
            show (((∏ a, Units.map e.toMonoidHom (s a) ^ w₁ i a : kˣ)) : k) =
              ∏ a, ((Units.map e.toMonoidHom (s a) ^ w₁ i a : kˣ) : k) from
              map_prod (Units.coeHom k) _ _,
            map_prod]
        exact Finset.prod_congr rfl fun a _ => by
          rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl
      · change e ((Matrix.diagonal _) i j) = (Matrix.diagonal _) i j
        rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero])
  have he_U : ∀ c (x : K₀), um e.toRingHom (evalPolyUnit (RingHom.id K₀) (pU₁ c) x) =
      evalPolyUnit e.toRingHom (pU₁ c) (e x) := fun c x => by
    have h := map_evalPolyUnit (RingHom.id K₀) e.toRingHom (pU₁ c) x
    simpa [um, RingHom.comp_id] using h
  have he_V : ∀ c (x : K₀), um e.toRingHom (evalPolyUnit (RingHom.id K₀) (pV₁ c) x) =
      evalPolyUnit e.toRingHom (pV₁ c) (e x) := fun c x => by
    have h := map_evalPolyUnit (RingHom.id K₀) e.toRingHom (pV₁ c) x
    simpa [um, RingHom.comp_id] using h
  have hvan : vanIdeal G₁_k = Ideal.map (MvPolynomial.map e.toRingHom) (vanIdeal G₁) := by
    ext q; constructor
    · intro hq
      have hq' : MvPolynomial.map e.symm.toRingHom q ∈ vanIdeal G₁ := fun g hg => by
        apply e.injective; rw [map_zero, ← he_ev, MvPolynomial.map_map,
          show e.toRingHom.comp e.symm.toRingHom = RingHom.id k from RingHom.ext e.apply_symm_apply,
          MvPolynomial.map_id]
        exact hq _ ⟨g, hg, rfl⟩
      rw [show q = MvPolynomial.map e.toRingHom (MvPolynomial.map e.symm.toRingHom q) by
        rw [MvPolynomial.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id k from RingHom.ext e.apply_symm_apply,
          MvPolynomial.map_id]]
      exact Ideal.mem_map_of_mem _ hq'
    · intro hq
      refine Submodule.span_induction (p := fun a _ => a ∈ vanIdeal G₁_k)
        ?_ (by intro _ _; simp)
        (fun a b _ _ ha hb g hg => by rw [map_add, ha g hg, hb g hg, add_zero])
        (fun s a _ ha g hg => by rw [smul_eq_mul, map_mul, ha g hg, mul_zero]) hq
      rintro _ ⟨q₀, hq₀, rfl⟩ _ ⟨g, hg, rfl⟩
      rw [he_ev, hq₀ g hg, map_zero]
  have hT_k : ∀ s : Fin r → kˣ, torUnit w₁ s ∈ G₁_k := fun s => by
    let s₀ : Fin r → K₀ˣ := fun a => Units.map e.symm.toMonoidHom (s a)
    have hmem : torUnit w₁ s₀ ∈ G₁ := by
      obtain ⟨g, hg, hge⟩ := hM₁.2.2.2.2.1 s₀
      have : g = torUnit w₁ s₀ := Units.ext hge; rwa [← this]
    refine ⟨torUnit w₁ s₀, hmem, ?_⟩
    change um e.toRingHom (torUnit w₁ s₀) = torUnit w₁ s
    rw [he_tor]; congr 1; funext a; exact Units.ext (e.apply_symm_apply (s a).val)
  have hU_k : ∀ c (x : k), evalPolyUnit e.toRingHom (pU₁ c) x ∈ G₁_k := fun c x => by
    refine ⟨(U₁ (eΔ c).1 (e.symm x)).val, (U₁ (eΔ c).1 (e.symm x)).2, ?_⟩
    change um e.toRingHom (U₁ (eΔ c).1 (e.symm x)).val = _
    rw [← hpU₁, he_U, e.apply_symm_apply]
  have hV_k : ∀ c (x : k), evalPolyUnit e.toRingHom (pV₁ c) x ∈ G₁_k := fun c x => by
    refine ⟨(V₁ (eΔ c).1 (e.symm x)).val, (V₁ (eΔ c).1 (e.symm x)).2, ?_⟩
    change um e.toRingHom (V₁ (eΔ c).1 (e.symm x)).val = _
    rw [← hpV₁, he_V, e.apply_symm_apply]
  have hU0_k : ∀ c, evalPolyUnit e.toRingHom (pU₁ c) 0 = 1 := fun c => by
    rw [show (0 : k) = e 0 from (map_zero e).symm, ← he_U, hpU₁,
      show (U₁ (eΔ c).1 0).val = 1 from (hFP₁ _ (eΔ c).2).pos.2.1]
    exact Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [um, h])
  have hV0_k : ∀ c, evalPolyUnit e.toRingHom (pV₁ c) 0 = 1 := fun c => by
    rw [show (0 : k) = e 0 from (map_zero e).symm, ← he_V, hpV₁,
      show (V₁ (eΔ c).1 0).val = 1 from (hFP₁ _ (eΔ c).2).neg.2.1]
    exact Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [um, h])
  have hUn_k : ∀ c (x : k), (evalPolyUnit e.toRingHom (pU₁ c) x)⁻¹ = evalPolyUnit e.toRingHom (pU₁ c) (-x) := fun c x => by
    rw [← e.apply_symm_apply x, ← he_U, ← map_neg, ← he_U, ← um_inv, hpU₁, hpU₁]
    congr 1; exact (eq_inv_of_mul_eq_one_right (by
      rw [← (hFP₁ _ (eΔ c).2).pos.2.2.1, add_neg_cancel, (hFP₁ _ (eΔ c).2).pos.2.1])).symm
  have hVn_k : ∀ c (x : k), (evalPolyUnit e.toRingHom (pV₁ c) x)⁻¹ = evalPolyUnit e.toRingHom (pV₁ c) (-x) := fun c x => by
    rw [← e.apply_symm_apply x, ← he_V, ← map_neg, ← he_V, ← um_inv, hpV₁, hpV₁]
    congr 1; exact (eq_inv_of_mul_eq_one_right (by
      rw [← (hFP₁ _ (eΔ c).2).neg.2.2.1, add_neg_cancel, (hFP₁ _ (eΔ c).2).neg.2.1])).symm
  have hdense : ∀ q : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₁ s} ∪
         {g | ∃ c x, g = evalPolyUnit e.toRingHom (pU₁ c) x ∨ g = evalPolyUnit e.toRingHom (pV₁ c) x}),
        eval (matPt g) q = 0) → q ∈ vanIdeal G₁_k := fun q hq => by
    let q₀ := MvPolynomial.map e.symm.toRingHom q
    have hq₀ : q₀ ∈ vanIdeal G₁ := fun g hg =>
      PinDense.density hM₁ ht₁ ⟨H, hreg₁, fun a => (he₁ a).mpr⟩ hFP₁ q₀ (fun x hx => by
        let S_k := Subgroup.closure
          ({g | ∃ s, g = torUnit w₁ s} ∪
           {g | ∃ c x, g = evalPolyUnit e.toRingHom (pU₁ c) x ∨ g = evalPolyUnit e.toRingHom (pV₁ c) x})
        let K_pre : Subgroup G₁ :=
          { carrier := {y : G₁ | um e.toRingHom y.val ∈ S_k}
            one_mem' := by
              change um e.toRingHom 1 ∈ S_k
              rw [show um e.toRingHom (1 : (Matrix (Fin n) (Fin n) K₀)ˣ) = 1 from
                Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [um, h])]
              exact S_k.one_mem
            mul_mem' := fun ha hb => by change um e.toRingHom (_ * _) ∈ S_k; rw [um_mul]; exact S_k.mul_mem ha hb
            inv_mem' := fun ha => by change um e.toRingHom _⁻¹ ∈ S_k; rw [um_inv]; exact S_k.inv_mem ha }
        have hle : Subgroup.closure (PinRigidity.generators (PinRigidity.TSet G₁ w₁) Δ U₁ V₁) ≤ K_pre :=
          (Subgroup.closure_le _).mpr fun y hy => by
            rcases hy with ⟨s, hs⟩ | ⟨a, ha, t0, rfl | rfl⟩
            · change um e.toRingHom y.val ∈ S_k
              have hy_eq : y.val = torUnit w₁ s := Units.ext hs
              rw [hy_eq, he_tor]; exact Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
            · change um e.toRingHom (U₁ a t0).val ∈ S_k
              let c := eΔ.symm ⟨a, ha⟩
              have hc : (eΔ c).1 = a := congrArg Subtype.val (eΔ.apply_symm_apply ⟨a, ha⟩)
              rw [← hc, ← hpU₁, he_U]; exact Subgroup.subset_closure (Or.inr ⟨c, e t0, Or.inl rfl⟩)
            · change um e.toRingHom (V₁ a t0).val ∈ S_k
              let c := eΔ.symm ⟨a, ha⟩
              have hc : (eΔ c).1 = a := congrArg Subtype.val (eΔ.apply_symm_apply ⟨a, ha⟩)
              rw [← hc, ← hpV₁, he_V]; exact Subgroup.subset_closure (Or.inr ⟨c, e t0, Or.inr rfl⟩)
        apply e.injective; rw [map_zero]
        change e (eval (matPt x.val) q₀) = 0
        rw [← he_ev, show MvPolynomial.map e.toRingHom q₀ = q by
          dsimp only [q₀]; rw [MvPolynomial.map_map,
            show e.toRingHom.comp e.symm.toRingHom = RingHom.id k from RingHom.ext e.apply_symm_apply,
            MvPolynomial.map_id]]
        exact hq _ (hle hx)) ⟨g, hg⟩
    rw [hvan, show q = MvPolynomial.map e.toRingHom q₀ by
      dsimp only [q₀]; rw [MvPolynomial.map_map,
        show e.toRingHom.comp e.symm.toRingHom = RingHom.id k from RingHom.ext e.apply_symm_apply,
        MvPolynomial.map_id]]
    exact Ideal.mem_map_of_mem _ hq₀
  exact ⟨hvan, hT_k, hU_k, hV_k, hU0_k, hV0_k, hUn_k, hVn_k, hdense⟩

/-- Helper: descend `evalPolyUnit incl pU 0 = 1` and additivity from `E` to `k` along `OL →+* k`. -/
private lemma evalPolyUnit_red_zero_neg {OL E k : Type} [CommRing OL] [Field E] [Infinite E] [Field k]
    {m : ℕ} (incl : OL →+* E) (hinj : Function.Injective incl) (red : OL →+* k)
    (pU : (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ)
    (h0 : evalPolyUnit incl pU 0 = 1)
    (hadd : ∀ a b : E, evalPolyUnit incl pU (a + b) = evalPolyUnit incl pU a * evalPolyUnit incl pU b) :
    evalPolyUnit red pU 0 = 1 ∧ ∀ x : k, (evalPolyUnit red pU x)⁻¹ = evalPolyUnit red pU (-x) := by
  have hred0 : evalPolyUnit red pU 0 = 1 :=
    Units.ext (Matrix.ext fun i l => by
      have hM : Polynomial.eval₂ incl 0 (pU.val i l) = (1 : Matrix (Fin m) (Fin m) E) i l :=
        congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val i l) h0
      rw [Polynomial.eval₂_at_zero] at hM
      have hc : (pU.val i l).coeff 0 = (1 : Matrix (Fin m) (Fin m) OL) i l := hinj (by
        by_cases hil : i = l <;> simpa [Matrix.one_apply, hil] using hM)
      change Polynomial.eval₂ red 0 (pU.val i l) = (1 : Matrix (Fin m) (Fin m) k) i l
      rw [Polynomial.eval₂_at_zero, hc]
      by_cases hil : i = l <;> simp [Matrix.one_apply, hil])
  have hadd_k : ∀ a b : k, evalPolyUnit red pU (a + b) = evalPolyUnit red pU a * evalPolyUnit red pU b := by
    intro a b; apply Units.ext; apply Matrix.ext; intro i l
    let Q : MvPolynomial Bool OL :=
      (pU.val i l).eval₂ C (X true + X false) -
        ∑ u : Fin m, (pU.val i u).eval₂ C (X true) * (pU.val u l).eval₂ C (X false)
    have hev : ∀ {R : Type} [CommRing R] (φ : OL →+* R) (g : Bool → R),
        eval₂ φ g Q = Polynomial.eval₂ φ (g true + g false) (pU.val i l) -
          ∑ u : Fin m, Polynomial.eval₂ φ (g true) (pU.val i u) * Polynomial.eval₂ φ (g false) (pU.val u l) := by
      intro R _ φ g
      have hc : (eval₂Hom φ g).comp C = φ := RingHom.ext fun r => eval₂_C φ g r
      have hL : eval₂Hom φ g ((pU.val i l).eval₂ C (X true + X false)) =
          Polynomial.eval₂ φ (g true + g false) (pU.val i l) := by
        rw [Polynomial.hom_eval₂, hc, map_add, eval₂Hom_X', eval₂Hom_X']
      have hT : ∀ (u : Fin m) (bl : Bool), eval₂Hom φ g ((pU.val i u).eval₂ C (X bl)) =
          Polynomial.eval₂ φ (g bl) (pU.val i u) := fun u bl => by
        rw [Polynomial.hom_eval₂, hc, eval₂Hom_X']
      have hT2 : ∀ (u : Fin m) (bl : Bool), eval₂Hom φ g ((pU.val u l).eval₂ C (X bl)) =
          Polynomial.eval₂ φ (g bl) (pU.val u l) := fun u bl => by
        rw [Polynomial.hom_eval₂, hc, eval₂Hom_X']
      change eval₂Hom φ g Q = _
      dsimp only [Q]
      rw [map_sub, map_sum, hL]
      congr 1
      refine Finset.sum_congr rfl fun u _ => by rw [map_mul, hT, hT2]
    have hQ0 : Q = 0 := by
      have h1 : MvPolynomial.map incl Q = 0 := MvPolynomial.funext fun g => by
        rw [eval_map, hev incl g]
        have hm := congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val i l) (hadd (g true) (g false))
        exact sub_eq_zero.mpr hm
      exact MvPolynomial.map_injective incl hinj (by simpa using h1)
    have h := congrArg (eval₂ red (fun bl => if bl then a else b)) hQ0
    rw [eval₂_zero, hev red] at h
    exact sub_eq_zero.mp (by
      have h' : Polynomial.eval₂ red (a + b) (pU.val i l) -
          ∑ u : Fin m, Polynomial.eval₂ red a (pU.val i u) * Polynomial.eval₂ red b (pU.val u l) = 0 := by
        simpa using h
      exact h')
  exact ⟨hred0, evalPolyUnit_zero_neg red pU hred0 hadd_k⟩

/-- Helper: conjugate a bi-polynomial isomorphism `ψ : G₁E ≃* G₂''` (with integral coordinates
`(f_c, h_c)` over `OL₂`) back to an automorphism `e : P ≃* P` via `b₁_OL₂` and `u_c₂`. -/
private lemma conj_bipoly_out
    {OL₂ E : Type} [CommRing OL₂] [Field E] {n m : ℕ}
    (inclL₂ : OL₂ →+* E)
    (b₁_OL₂ : (Matrix (Fin n) (Fin n) OL₂)ˣ)
    (u_c₂ : (Matrix (Fin m) (Fin m) OL₂)ˣ)
    (b₁_E : (Matrix (Fin n) (Fin n) E)ˣ) (hb₁ : um inclL₂ b₁_OL₂ = b₁_E)
    (u_c_E : (Matrix (Fin m) (Fin m) E)ˣ) (huc : um inclL₂ u_c₂ = u_c_E)
    (P G₁E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hP_eq : P = G₁E.map (MulAut.conj b₁_E).toMonoidHom)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj u_c_E⁻¹).toMonoidHom)
    (φ : P ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hφ_f : ∀ x : P, ∀ i, matPt (φ x).val i = eval (matPt x.val) (f_E i))
    (hφ_h : ∀ y : G₂', ∀ i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i))
    (ψ : G₁E ≃* G₂'')
    (fψ : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (hψ : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hψ_f : ∀ x : G₁E, ∀ i, matPt (ψ x).val i = eval (matPt x.val) (fψ i))
    (hψ_h : ∀ y : G₂'', ∀ i, matPt (ψ.symm y).val i = eval (matPt y.val) (hψ i))
    (f_c : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL₂)
    (h_c : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL₂)
    (hf_c : ∀ y : G₂'', ∀ i, matPt (ψ.symm y).val i = eval₂ inclL₂ (matPt y.val) (f_c i))
    (hh_c : ∀ x : G₁E, ∀ i, matPt (ψ x).val i = eval₂ inclL₂ (matPt x.val) (h_c i)) :
    ∃ (e : P ≃* P),
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e z).val i = eval (matPt z.val) b) ∧
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e.symm z).val i = eval (matPt z.val) b) ∧
      ∃ (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL₂)
        (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL₂),
        (∀ x : P, ∀ i, matPt (e x).val i = eval₂ inclL₂ (matPt (φ x).val) (f i)) ∧
        (∀ x : P, ∀ i, matPt (φ x).val i = eval₂ inclL₂ (matPt (e x).val) (h i)) := by
  let e_P_G1 : P ≃* G₁E := (MulEquiv.subgroupMap (MulAut.conj b₁_E⁻¹) P).trans (MulEquiv.subgroupCongr (by
    ext g; rw [hP_eq]; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; change b₁_E⁻¹ * (b₁_E * y * b₁_E⁻¹) * b₁_E⁻¹⁻¹ ∈ G₁E
      have : b₁_E⁻¹ * (b₁_E * y * b₁_E⁻¹) * b₁_E⁻¹⁻¹ = y := by group
      rwa [this]
    · intro hg; refine ⟨b₁_E * g * b₁_E⁻¹, ⟨g, hg, rfl⟩, ?_⟩
      change b₁_E⁻¹ * (b₁_E * g * b₁_E⁻¹) * b₁_E⁻¹⁻¹ = g; group))
  let e_G2_G2'' : G₂' ≃* G₂'' := (MulEquiv.subgroupMap (MulAut.conj u_c_E⁻¹) G₂').trans (MulEquiv.subgroupCongr hG₂''_eq.symm)
  let e : P ≃* P := ((φ.trans e_G2_G2'').trans ψ.symm).trans e_P_G1.symm
  let f_out : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL₂ := fun i =>
    eval₂ C (matConjPoly u_c₂⁻¹) (eval₂ C f_c (matConjPoly b₁_OL₂ i))
  let h_out : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL₂ := fun i =>
    eval₂ C (matConjPoly b₁_OL₂⁻¹) (eval₂ C h_c (matConjPoly u_c₂ i))
  have heP_val : ∀ z : P, (e_P_G1 z).val = b₁_E⁻¹ * z.val * b₁_E⁻¹⁻¹ := fun _ => rfl
  have heG2_val : ∀ z : G₂', (e_G2_G2'' z).val = u_c_E⁻¹ * z.val * u_c_E⁻¹⁻¹ := fun _ => rfl
  have heG2s_val : ∀ z : G₂'', (e_G2_G2''.symm z).val = u_c_E * z.val * u_c_E⁻¹ := fun z => by
    have h := congrArg Subtype.val (e_G2_G2''.apply_symm_apply z)
    rw [heG2_val] at h
    have h2 := congrArg (fun w => u_c_E * w * u_c_E⁻¹) h
    have hL : u_c_E * (u_c_E⁻¹ * (e_G2_G2''.symm z).val * u_c_E⁻¹⁻¹) * u_c_E⁻¹ = (e_G2_G2''.symm z).val := by group
    exact hL.symm.trans h2
  have he_val : ∀ x : P, (e x).val = b₁_E * (ψ.symm (e_G2_G2'' (φ x))).val * b₁_E⁻¹ := fun x => by
    change b₁_E⁻¹⁻¹ * (ψ.symm (e_G2_G2'' (φ x))).val * b₁_E⁻¹⁻¹⁻¹ = _
    simp only [inv_inv]
  have hmc_E : ∀ {s : ℕ} (g x : (Matrix (Fin s) (Fin s) E)ˣ) (i : Bool × Fin s × Fin s),
      eval (matPt x) (matConjPoly g i) = matPt (g * x * g⁻¹) i := fun g x i => by
    simpa [eval₂_id] using eval₂_matConjPoly (RingHom.id E) g x i
  have he_poly : ∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e z).val i = eval (matPt z.val) b := fun i => by
    refine ⟨eval₂ C f_E (eval₂ C (matConjPoly u_c_E⁻¹) (eval₂ C hψ (matConjPoly b₁_E i))), fun z => ?_⟩
    rw [he_val, ← hmc_E b₁_E, eval_bind1_eq, eval_bind1_eq, eval_bind1_eq]
    have h1 : (fun j => eval (matPt z.val) (f_E j)) = matPt (φ z).val := funext fun j => (hφ_f z j).symm
    rw [h1]
    have h2 : (fun j => eval (matPt (φ z).val) (matConjPoly u_c_E⁻¹ j)) = matPt (e_G2_G2'' (φ z)).val :=
      funext fun j => (hmc_E u_c_E⁻¹ (φ z).val j).trans (congrArg (fun w => matPt w j) (heG2_val (φ z)).symm)
    rw [h2]
    have h3 : (fun j => eval (matPt (e_G2_G2'' (φ z)).val) (hψ j)) = matPt (ψ.symm (e_G2_G2'' (φ z))).val :=
      funext fun j => (hψ_h (e_G2_G2'' (φ z)) j).symm
    rw [h3]
  have he_symm_poly : ∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e.symm z).val i = eval (matPt z.val) b := fun i => by
    refine ⟨eval₂ C (matConjPoly b₁_E⁻¹) (eval₂ C fψ (eval₂ C (matConjPoly u_c_E) (h_E i))), fun z => ?_⟩
    have hval : (e.symm z).val = (φ.symm (e_G2_G2''.symm (ψ (e_P_G1 z)))).val := rfl
    rw [hval, hφ_h, eval_bind1_eq, eval_bind1_eq, eval_bind1_eq]
    have h1 : (fun j => eval (matPt z.val) (matConjPoly b₁_E⁻¹ j)) = matPt (e_P_G1 z).val :=
      funext fun j => (hmc_E b₁_E⁻¹ z.val j).trans (congrArg (fun w => matPt w j) (heP_val z).symm)
    rw [h1]
    have h2 : (fun j => eval (matPt (e_P_G1 z).val) (fψ j)) = matPt (ψ (e_P_G1 z)).val :=
      funext fun j => (hψ_f (e_P_G1 z) j).symm
    rw [h2]
    have h3 : (fun j => eval (matPt (ψ (e_P_G1 z)).val) (matConjPoly u_c_E j)) = matPt (e_G2_G2''.symm (ψ (e_P_G1 z))).val :=
      funext fun j => (hmc_E u_c_E (ψ (e_P_G1 z)).val j).trans (congrArg (fun w => matPt w j) (heG2s_val _).symm)
    rw [h3]
  have hbind : ∀ {σ τ : Type} (g : σ → E) (Q : τ → MvPolynomial σ OL₂) (P₀ : MvPolynomial τ OL₂),
      eval₂ inclL₂ g (eval₂ C Q P₀) = eval₂ inclL₂ (fun j => eval₂ inclL₂ g (Q j)) P₀ :=
    fun g Q P₀ => by
      change eval₂Hom inclL₂ g (eval₂ C Q P₀) = _
      rw [MvPolynomial.hom_eval₂]; congr 1; ext r; exact eval₂_C inclL₂ g r
  refine ⟨e, he_poly, he_symm_poly, f_out, h_out, ?_, ?_⟩
  · intro x i
    rw [he_val, ← hb₁, ← eval₂_matConjPoly inclL₂ b₁_OL₂]
    dsimp only [f_out]
    rw [hbind, hbind]
    have h1 : (fun j => eval₂ inclL₂ (matPt (φ x).val) (matConjPoly u_c₂⁻¹ j)) = matPt (e_G2_G2'' (φ x)).val :=
      funext fun j => by
        rw [eval₂_matConjPoly]
        change matPt (um inclL₂ u_c₂⁻¹ * (φ x).val * (um inclL₂ u_c₂⁻¹)⁻¹) j = _
        rw [um_inv, huc]
        exact congrArg (fun w => matPt w j) (heG2_val (φ x)).symm
    have h2 : (fun j => eval₂ inclL₂ (matPt (e_G2_G2'' (φ x)).val) (f_c j)) = matPt (ψ.symm (e_G2_G2'' (φ x))).val :=
      funext fun j => (hf_c (e_G2_G2'' (φ x)) j).symm
    rw [h1, h2]
  · intro x i
    have hφ_eq : (φ x).val = u_c_E * (ψ (e_P_G1 (e x))).val * u_c_E⁻¹ := by
      have he1 : e_G2_G2'' (φ x) = ψ (e_P_G1 (e x)) := by
        change e_G2_G2'' (φ x) = ψ (e_P_G1 (e_P_G1.symm (ψ.symm (e_G2_G2'' (φ x)))))
        rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      rw [← he1, heG2_val]; group
    rw [hφ_eq, ← huc, ← eval₂_matConjPoly inclL₂ u_c₂]
    dsimp only [h_out]
    rw [hbind, hbind]
    have h1 : (fun j => eval₂ inclL₂ (matPt (e x).val) (matConjPoly b₁_OL₂⁻¹ j)) = matPt (e_P_G1 (e x)).val :=
      funext fun j => by
        rw [eval₂_matConjPoly]
        change matPt (um inclL₂ b₁_OL₂⁻¹ * (e x).val * (um inclL₂ b₁_OL₂⁻¹)⁻¹) j = _
        rw [um_inv, hb₁]
        exact congrArg (fun w => matPt w j) (heP_val (e x)).symm
    have h2 : (fun j => eval₂ inclL₂ (matPt (e_P_G1 (e x)).val) (h_c j)) = matPt (ψ (e_P_G1 (e x))).val :=
      funext fun j => (hh_c (e_P_G1 (e x)) j).symm
    rw [h1, h2]

/-- Main Cell-Bridge theorem: aligns `G₁, G₁E, G₁_k, G₂'', R₂'`, lifts all simple root pairs over
`OL₂`, builds the mutually inverse bi-polynomial isomorphism `ψ : G₁E ≃* G₂''`, descends it via
`CellBridgeB.cell_bridge_descent`, and conjugates back by `b₁_OL₂` and `u_c₂`! -/
theorem lift_pairs_and_cell_bridge
    {p t n m d₁ c r r₂ : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₁ : 0 < d₁)
    {E Γ₀ : Type} [Field E] [CharP E p] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D : Subfield E)
    (κ : Type) [Field κ] [CharP κ p]
    (e_K0 : constClosure E p t ≃+* AlgebraicClosure κ)
    (red_OE : OE →+* AlgebraicClosure κ)
    (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (π : OE.comap D.subtype) (hπ_irr : Irreducible π) (hπ_lt : Valued.v (R := E) π.val.val < 1)
    (hred_OE_K0 : ∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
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
        (∀ x : L, ∃ cc : ι_b → D,
          x.val = ∑ i : ι_b, (cc i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (cc i).val ∈ OE)) ∧
        (∀ cc : ι_b → D, ∑ i : ι_b, (cc i).val * (b i).val.val = 0 → ∀ i, cc i = 0))
    (ι_E : AlgebraicClosure (ZMod p) →+* E)
    (G₀ : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (w₁ : Fin n → Fin r → ℤ) (R₀ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (b₁ : (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (G₁E P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP_eq : P = G₁E.map (MulAut.conj (um ι_E b₁)).toMonoidHom)
    (hM_G₁ : SatakeData.model (G₀.map (MulAut.conj b₁⁻¹).toMonoidHom) w₁ R₀)
    (hM_G₁E : SatakeData.model G₁E w₁ R₀)
    (hG₁_to_E : ∀ g ∈ G₀.map (MulAut.conj b₁⁻¹).toMonoidHom, um ι_E g ∈ G₁E)
    (hG₁E_cl : ∀ y : (Matrix (Fin n) (Fin n) E)ˣ, (∀ f ∈ vanIdeal G₁E, eval (matPt y) f = 0) → y ∈ G₁E)
    (hvan_G₁E : vanIdeal G₁E = Ideal.map (MvPolynomial.map ι_E) (vanIdeal (G₀.map (MulAut.conj b₁⁻¹).toMonoidHom)))
    {H : Type} [Monoid H] (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (u_c₁ : (Matrix (Fin m) (Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype))ˣ)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (um ((Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype.comp (OE.comap _).subtype) u_c₁)⁻¹).toMonoidHom)
    (hR₂_data : RootS.Data R₂_pairs)
    (hM_G₂'' : PinBundle.Model G₂'' w₂ R₂_pairs)
    (hM_R₂' : PinBundle.Model R₂' w₂ R₂_pairs)
    (hred_G₂''_R₂' : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂'' →
      (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1) →
      (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1) →
      matRedOE (Valued.v (R := E))
        (red_OE.comp { toFun := fun (x : (Valued.v (R := E)).valuationSubring) => ⟨x.val, by rw [hval_OE]; exact x.2⟩
                       map_one' := Subtype.ext rfl
                       map_mul' := fun _ _ => Subtype.ext rfl
                       map_zero' := Subtype.ext rfl
                       map_add' := fun _ _ => Subtype.ext rfl }) g hle hlei ∈ R₂')
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL₁ : Fin c → MvPolynomial (Bool × Fin m × Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype))
    (D_kd₁ : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁)))
    (J₂_OL₁ : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype)))
    (hJ₂_OL₁_iff : ∀ f, f ∈ J₂_OL₁ ↔ ∀ g ∈ G₂'', eval₂ ((Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype.comp (OE.comap _).subtype) (matPt g) f = 0)
    (ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype)
    (hι_kd₁_val : ∀ z : finSubfieldA E p (t * d₁), (ι_kd₁_OL₁ z).1.1 = z.1)
    (hvan_G₂'' : vanIdeal G₂'' = Ideal.map (MvPolynomial.map ((Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})).subtype.comp (OE.comap _).subtype)) J₂_OL₁)
    (hvan_R₂' : vanIdeal R₂' = Ideal.map (MvPolynomial.map (redSub OE red_OE (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x})))) J₂_OL₁)
    (hg_mem₁ : ∀ i, g_OL₁ i ∈ J₂_OL₁)
    (hD_span₁ : ∀ h ∈ vanIdeal R₂', ∃ M : ℕ,
      (MvPolynomial.map ((redSub OE red_OE (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))).comp ι_kd₁_OL₁) D_kd₁) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map (redSub OE red_OE (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))) (g_OL₁ i)))
    (hD_one₁ : eval (matPt (1 : (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ))
      (MvPolynomial.map ((redSub OE red_OE (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))).comp ι_kd₁_OL₁) D_kd₁) ≠ 0)
    (hjac_one₁ : eval (matPt (1 : (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map (redSub OE red_OE (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))) (g_OL₁ i))).det ≠ 0)
    (φ : P ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hφ_f : ∀ x : P, ∀ i, matPt (φ x).val i = eval (matPt x.val) (f_E i))
    (hφ_h : ∀ y : G₂', ∀ i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i)) :
    let q := p ^ t
    ∃ (e : P ≃* P) (d₂ : ℕ) (_ : 0 < d₂),
      let L₂ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₂) = x})
      let OL₂ := OE.comap L₂.subtype
      let inclL₂ := L₂.subtype.comp OL₂.subtype
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e z).val i = eval (matPt z.val) b) ∧
      (∀ i, ∃ b : MvPolynomial (Bool × Fin n × Fin n) E, ∀ z : P, matPt (e.symm z).val i = eval (matPt z.val) b) ∧
      ∃ (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL₂)
        (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL₂),
        (∀ x : P, ∀ i, matPt (e x).val i = eval₂ inclL₂ (matPt (φ x).val) (f i)) ∧
        (∀ x : P, ∀ i, matPt (φ x).val i = eval₂ inclL₂ (matPt (e x).val) (h i)) := by
  classical
  intro q
  have hp : p.Prime := Fact.out
  let K₀ := AlgebraicClosure (ZMod p)
  let k := AlgebraicClosure κ
  let G₁ := G₀.map (MulAut.conj b₁⁻¹).toMonoidHom
  let L₁ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})
  let OL₁ := OE.comap L₁.subtype
  let inclL₁ := L₁.subtype.comp OL₁.subtype
  -- Step 1-2: Align tori and root data of `G₁` and `G₁E` with `(w₂, R₂_pairs)`.
  obtain ⟨w₁', hM_G₁', hM_G₁E'⟩ := align_G1_with_G2 ι_E b₁ (um inclL₁ u_c₁) G₁ G₁E P G₂' G₂''
    hP_eq hG₂''_eq w₁ R₀ w₂ R₂_pairs hM_G₁ hM_G₁E hR₂_data hM_G₂'' φ f_E h_E hφ_f hφ_h
  -- Step 3: Uniform simple-root set `Δ` shared by `G₁, G₁E, G₂'', R₂'`.
  obtain ⟨v_H, _, hβ_ex, hΔ_all⟩ := exists_uniform_delta R₂_pairs (fun pr hpr => ((hM_R₂'.2.2.2.2.2.2 pr.1 pr.2).mp hpr).1.1)
  let H_ht := PinHeight.height v_H
  let Δ : Finset (Fin r₂ → ℤ) := (PinHeight.chosen R₂_pairs v_H).image Prod.fst
  choose β hβ_mem using fun α : Δ => hβ_ex α.1 α.2
  let β_fn : (Fin r₂ → ℤ) → (Fin r₂ → ℤ) := fun α => if h : α ∈ Δ then β ⟨α, h⟩ else 0
  have hβ_fn : ∀ α ∈ Δ, (α, β_fn α) ∈ R₂_pairs := fun α hα => by simp only [β_fn, hα, dite_true]; exact hβ_mem ⟨α, hα⟩
  obtain ⟨T₁, ht₁⟩ := mk_torus_chart hM_G₁'
  obtain ⟨T₁E, ht₁E⟩ := mk_torus_chart hM_G₁E'
  obtain ⟨T₂, ht₂⟩ := mk_torus_chart hM_G₂''
  obtain ⟨TR, htR⟩ := mk_torus_chart hM_R₂'
  choose p₁_c hp₁_c using fun α : Δ => ((hM_G₁'.2.2.2.2.2.2 α.1 (β_fn α.1)).mp (hβ_fn α.1 α.2)).1.2
  choose p₁E_c hp₁E_c using fun α : Δ => ((hM_G₁E'.2.2.2.2.2.2 α.1 (β_fn α.1)).mp (hβ_fn α.1 α.2)).1.2
  choose p₂_c hp₂_c using fun α : Δ => ((hM_G₂''.2.2.2.2.2.2 α.1 (β_fn α.1)).mp (hβ_fn α.1 α.2)).1.2
  choose pR_c hpR_c using fun α : Δ => ((hM_R₂'.2.2.2.2.2.2 α.1 (β_fn α.1)).mp (hβ_fn α.1 α.2)).1.2
  let p₁ : (Fin r₂ → ℤ) → Matrix (Fin n) (Fin n) K₀ := fun α => if h : α ∈ Δ then p₁_c ⟨α, h⟩ else 0
  let p₁E : (Fin r₂ → ℤ) → Matrix (Fin n) (Fin n) E := fun α => if h : α ∈ Δ then p₁E_c ⟨α, h⟩ else 0
  let p₂ : (Fin r₂ → ℤ) → Matrix (Fin m) (Fin m) E := fun α => if h : α ∈ Δ then p₂_c ⟨α, h⟩ else 0
  let pR : (Fin r₂ → ℤ) → Matrix (Fin m) (Fin m) k := fun α => if h : α ∈ Δ then pR_c ⟨α, h⟩ else 0
  obtain ⟨U₁, V₁, hFP₁⟩ := PinFlag.family hM_G₁' ht₁ β_fn hβ_fn p₁ (fun α hα => by simp only [p₁, hα, dite_true]; exact hp₁_c ⟨α, hα⟩)
  obtain ⟨U₁Er, V₁Er, hFP₁Er⟩ := PinFlag.family hM_G₁E' ht₁E β_fn hβ_fn p₁E (fun α hα => by simp only [p₁E, hα, dite_true]; exact hp₁E_c ⟨α, hα⟩)
  obtain ⟨U₂, V₂, hFP₂⟩ := PinFlag.family hM_G₂'' ht₂ β_fn hβ_fn p₂ (fun α hα => by simp only [p₂, hα, dite_true]; exact hp₂_c ⟨α, hα⟩)
  obtain ⟨U_R, V_R, hFP_R⟩ := PinFlag.family hM_R₂' htR β_fn hβ_fn pR (fun α hα => by simp only [pR, hα, dite_true]; exact hpR_c ⟨α, hα⟩)
  -- Step 4: Base-change `(U₁ α, V₁ α)` to `G₁E` and align with `(U₁Er, V₁Er)`!
  have hG₁E_cl_van : ∀ y : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ f ∈ Ideal.map (MvPolynomial.map ι_E) (vanIdeal G₁), eval (matPt y) f = 0) → y ∈ G₁E :=
    fun y hy => hG₁E_cl y (hvan_G₁E.symm ▸ hy)
  let eΔ : Fin Δ.card ≃ Δ := (Fintype.equivFinOfCardEq (Fintype.card_coe Δ)).symm
  have hbc : ∀ j : Fin Δ.card,
      ∃ (pU pV : (Matrix (Fin n) (Fin n) (Polynomial K₀))ˣ) (s : Eˣ)
        (hU_mem : ∀ x : E, evalPolyUnit ι_E pU x ∈ G₁E)
        (hV_mem : ∀ x : E, evalPolyUnit ι_E pV x ∈ G₁E),
        (∀ x : K₀, evalPolyUnit (RingHom.id K₀) pU x = (U₁ (eΔ j).1 x).val) ∧
        (∀ x : K₀, evalPolyUnit (RingHom.id K₀) pV x = (V₁ (eΔ j).1 x).val) ∧
        PinFlag.FullPair T₁E w₁' (eΔ j).1 (β_fn (eΔ j).1) ((s : E) • p₁E (eΔ j).1)
          (fun x => ⟨evalPolyUnit ι_E pU x, hU_mem x⟩)
          (fun x => ⟨evalPolyUnit ι_E pV x, hV_mem x⟩) := fun j => by
    let α := (eΔ j).1; have hα : α ∈ Δ := (eΔ j).2
    obtain ⟨pU, hpU_ev, hpU_rm⟩ := rootMap_base_change ι_E G₁ G₁E hG₁_to_E hG₁E_cl_van ht₁ ht₁E (hFP₁ α hα).pos
    obtain ⟨pV, hpV_ev, hpV_rm⟩ := rootMap_base_change ι_E G₁ G₁E hG₁_to_E hG₁E_cl_van ht₁ ht₁E (hFP₁ α hα).neg
    have hpU_id : ∀ x : K₀, evalPolyUnit (RingHom.id K₀) pU x = (U₁ α x).val := fun x =>
      (show evalPolyUnit (RingHom.id K₀) pU x = Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pU by
        apply Units.ext; apply Matrix.ext; intro i l; exact Polynomial.eval₂_id).trans (hpU_ev x)
    have hpV_id : ∀ x : K₀, evalPolyUnit (RingHom.id K₀) pV x = (V₁ α x).val := fun x =>
      (show evalPolyUnit (RingHom.id K₀) pV x = Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pV by
        apply Units.ext; apply Matrix.ext; intro i l; exact Polynomial.eval₂_id).trans (hpV_ev x)
    have hex_K0 : ∀ (x y : K₀) (z : K₀ˣ), z.val = 1 + x * y →
        evalPolyUnit (RingHom.id K₀) pU x * evalPolyUnit (RingHom.id K₀) pV y =
          evalPolyUnit (RingHom.id K₀) pV (y / z.val) * torUnit w₁' (coEval (β_fn α) z) *
            evalPolyUnit (RingHom.id K₀) pU (x / z.val) := fun x y z hz => by
      simp only [hpU_id, hpV_id]
      have h := congrArg Subtype.val ((hFP₁ α hα).data.exchange x y z hz)
      have hcor : (PinFlag.coroot T₁ (β_fn α) z).val = torUnit w₁' (coEval (β_fn α) z) :=
        Units.ext (ht₁ (coEval (β_fn α) z))
      simpa only [Subgroup.coe_mul, hcor] using h
    have hex_E := rootPair_exchange_base_change ι_E pU pV w₁' (β_fn α) hex_K0
    let UE : E → G₁E := fun x => ⟨evalPolyUnit ι_E pU x, hpU_rm.2.2.2.1 x⟩
    let VE : E → G₁E := fun x => ⟨evalPolyUnit ι_E pV x, hpV_rm.2.2.2.1 x⟩
    obtain ⟨s, hs⟩ := match_fullPair_rootMaps ht₁E (hFP₁ α hα).pos.1 (hFP₁ α hα).pair (hFP₁Er α hα)
      (U_E := UE) (V_E := VE) hpU_rm hpV_rm hex_E
    exact ⟨pU, pV, s, hpU_rm.2.2.2.1, hpV_rm.2.2.2.1, hpU_id, hpV_id, hs⟩
  choose pU₁ pV₁ s₁ hU₁_mem hV₁_mem hpU₁_id hpV₁_id hFP₁E_raw using hbc
  -- Step 5: Pick `d₂` (`d₁ ∣ d₂`) covering `b₁, b₁⁻¹, pU₁, pV₁`, and finite generators `S₁` of `vanIdeal G₁`.
  obtain ⟨S₁_fin, hS₁_span⟩ := (IsNoetherian.noetherian (vanIdeal G₁))
  let polyC : MvPolynomial (Bool × Fin n × Fin n) K₀ → Finset K₀ := fun f => f.support.image f.coeff
  let uPolyC : (Matrix (Fin n) (Fin n) (Polynomial K₀))ˣ → Finset K₀ := fun u =>
    Finset.univ.biUnion fun pr : Fin n × Fin n =>
      ((u.val pr.1 pr.2).support.image (u.val pr.1 pr.2).coeff) ∪
      ((u.inv pr.1 pr.2).support.image (u.inv pr.1 pr.2).coeff)
  let S_K0 : Finset K₀ :=
    (Finset.univ.biUnion fun pr : Fin n × Fin n => {b₁.val pr.1 pr.2, b₁.inv pr.1 pr.2}) ∪
    (Finset.univ.biUnion fun j : Fin Δ.card => uPolyC (pU₁ j) ∪ uPolyC (pV₁ j)) ∪
    (S₁_fin.biUnion polyC)
  obtain ⟨d₂, hd₂_pos, hd₁₂, hS_pow⟩ := exists_mult_d_covering_K0 ht hd₁ ι_E S_K0
  -- Step 6: Build `L₂, OL₂, kd₂, red₂, b₁_OL₂, U₁_kd, V₁_kd` and lift `J₂_OL₁ → J₂_OL₂`.
  let L₂ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₂) = x})
  let OL₂ := OE.comap L₂.subtype
  let inclL₂ := L₂.subtype.comp OL₂.subtype
  let red₂ := redSub OE red_OE L₂
  have hL1_L2 : L₁ ≤ L₂ := Subfield.closure_le.mpr (by
    rintro x (hx | hx)
    · exact Subfield.subset_closure (Or.inl hx)
    · exact Subfield.subset_closure (Or.inr (pow_q_dvd_eq_self hd₁₂ hx)))
  have hD_L1 : D ≤ L₁ := fun _ hx => Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩)
  let ι_1_2 : OL₁ →+* OL₂ := ((Subfield.inclusion hL1_L2).comp OL₁.subtype).codRestrict OL₂ (fun x => x.2)
  let kd₂ := finSubfieldA E p (t * d₂)
  let ι_kd₂_OL₂ : kd₂ →+* OL₂ :=
    { toFun := fun z => ⟨⟨z.1, Subfield.subset_closure (Or.inr (by
        change z.1 ^ (q ^ d₂) = z.1; rw [show q ^ d₂ = p ^ (t * d₂) by rw [pow_mul]]; exact z.2))⟩,
        by show z.1 ∈ OE; rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₂_pos) z.2⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  let e_K0_K0 : K₀ ≃+* k := (constClosureEquivK0 ht ι_E).trans e_K0
  have he_kd_eq : ∀ (x : K₀) (hx : (ι_E x) ^ (p ^ (t * d₂)) = ι_E x),
      red₂ (ι_kd₂_OL₂ ⟨ι_E x, hx⟩) = e_K0_K0 x := fun x hx =>
    hred_OE_K0 ⟨ι_E x, ⟨d₂, hd₂_pos, hx⟩⟩ (by rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₂_pos) hx)
  obtain ⟨b₁_OL₂, hb₁_val⟩ := lift_K0_unit_to_OL ht hd₂_pos OE hval_OE (D := D) (L₂ := L₂) rfl ι_E b₁
    (fun i j =>
      ⟨hS_pow _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp⟩))),
       hS_pow _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp⟩)))⟩)
  have hUV_kd : ∀ j : Fin Δ.card,
      (∃ u_kd : (Matrix (Fin n) (Fin n) (Polynomial kd₂))ˣ,
        (∀ i l d, ((u_kd.val i l).coeff d).1 = ι_E ((pU₁ j i l).coeff d)) ∧
        (∀ i l d, ((u_kd.inv i l).coeff d).1 = ι_E ((pU₁ j).inv i l |>.coeff d))) ∧
      (∃ v_kd : (Matrix (Fin n) (Fin n) (Polynomial kd₂))ˣ,
        (∀ i l d, ((v_kd.val i l).coeff d).1 = ι_E ((pV₁ j i l).coeff d)) ∧
        (∀ i l d, ((v_kd.inv i l).coeff d).1 = ι_E ((pV₁ j).inv i l |>.coeff d))) := fun j =>
    ⟨lift_poly_unit_kd ι_E (pU₁ j) fun i l d =>
      ⟨by by_cases hd : d ∈ ((pU₁ j).val i l).support
          · exact hS_pow _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨(i, l), Finset.mem_univ _, Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ hd)⟩)⟩)))
          · rw [Polynomial.notMem_support_iff.mp hd, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)],
       by by_cases hd : d ∈ ((pU₁ j).inv i l).support
          · exact hS_pow _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨(i, l), Finset.mem_univ _, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ hd)⟩)⟩)))
          · rw [Polynomial.notMem_support_iff.mp hd, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]⟩,
     lift_poly_unit_kd ι_E (pV₁ j) fun i l d =>
      ⟨by by_cases hd : d ∈ ((pV₁ j).val i l).support
          · exact hS_pow _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨(i, l), Finset.mem_univ _, Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ hd)⟩)⟩)))
          · rw [Polynomial.notMem_support_iff.mp hd, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)],
       by by_cases hd : d ∈ ((pV₁ j).inv i l).support
          · exact hS_pow _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨(i, l), Finset.mem_univ _, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ hd)⟩)⟩)))
          · rw [Polynomial.notMem_support_iff.mp hd, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]⟩⟩
  choose U₁_kd hU₁_kd_val hU₁_kd_inv using fun j => (hUV_kd j).1
  choose V₁_kd hV₁_kd_val hV₁_kd_inv using fun j => (hUV_kd j).2
  -- Step 7: Obtain `OL₂` DVR/PS/basis data, lift `J₂_OL₁ → J₂_OL₂`, and lift every root pair `(U₂, V₂)` over `OL₂`.
  obtain ⟨e₂, ι_b₂, hfin₂, b₂, hπ₂_irr, hdvr₂, hcomp₂, heC₂, heX₂, hcoord₂, hli₂⟩ := mk_hOL_data hOL_ext d₂ hd₂_pos
  let π₂ : OL₂ := ⟨⟨π.val.val, (le_trans hD_L1 hL1_L2) π.val.2⟩, π.2⟩
  have hπ₂_ne : π₂.val.val ≠ 0 := fun h0 => hπ_irr.ne_zero (Subtype.ext (Subtype.ext h0))
  let ι_kd1_2 : finSubfieldA E p (t * d₁) →+* kd₂ :=
    { toFun := fun z => ⟨z.1, by
        change z.1 ^ (p ^ (t * d₂)) = z.1
        rw [pow_mul]
        exact pow_q_dvd_eq_self (q := p ^ t) (x := z.1) hd₁₂ (by rw [← pow_mul]; exact z.2)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let J₂_OL₂ : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₂) :=
    { carrier := {f | ∀ g ∈ G₂'', eval₂ inclL₂ (matPt g) f = 0}, add_mem' := fun ha hb g hg => by rw [eval₂_add, ha g hg, hb g hg, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun r {a} ha g hg => by rw [smul_eq_mul, eval₂_mul, ha g hg, mul_zero] }
  obtain ⟨hJ₂_E, hfiber₂_eq, hJ₂_tf, hunit_J₂, hg_mem₂, hD_span₂, hD_one₂, hjac_one₂⟩ :=
    lift_J2_OL1_to_OL2 ht hd₁ hd₂_pos hd₁₂ OE hval_OE D L₁ L₂ hD_L1 hL1_L2 rfl rfl red_OE
      ρ J hJ_iff G₂' G₂'' hG₂_cut u_c₁ hG₂''_eq b₂ hcoord₂ hli₂ π₂ hπ₂_ne cols g_OL₁ D_kd₁
      ι_kd₁_OL₁ hι_kd₁_val ι_kd₂_OL₂ (fun _ => rfl) ι_kd1_2 (fun _ => rfl)
      J₂_OL₁ hJ₂_OL₁_iff J₂_OL₂ (fun _ => Iff.rfl) hvan_G₂'' hg_mem₁
      (fun h hh => hD_span₁ h (hvan_R₂'.symm ▸ hh)) hD_one₁ hjac_one₁
  let red_OE' : (Valued.v (R := E)).valuationSubring →+* k :=
    red_OE.comp { toFun := fun x => ⟨x.val, by rw [hval_OE]; exact x.2⟩
                  map_one' := Subtype.ext rfl
                  map_mul' := fun _ _ => Subtype.ext rfl
                  map_zero' := Subtype.ext rfl
                  map_add' := fun _ _ => Subtype.ext rfl }
  have hred_OE'_ker : ∀ x, red_OE' x = 0 ↔ Valued.v (R := E) x.val < 1 := fun x => hred_OE_ker _
  have hred_OE'_surj : Function.Surjective red_OE' := fun y => by
    obtain ⟨x, hx⟩ := hred_OE_surj y
    exact ⟨⟨x.val, by rw [← hval_OE]; exact x.2⟩, hx⟩
  have : IsDiscreteValuationRing OL₂ := hdvr₂
  have : IsAdicComplete (maximalIdeal OL₂) OL₂ := hcomp₂
  have hred₂_ker_surj := dvr_red_ker_and_surj hval_OE kd₂.subtype inclL₂ (fun x => x.2)
    red_OE hred_OE_ker e₂ π₂ hπ₂_irr heC₂ heX₂ hπ_lt
  have hlift_pairs : ∀ j : Fin Δ.card,
      ∃ (pU pV : (Matrix (Fin m) (Fin m) (Polynomial OL₂))ˣ) (s : Eˣ) (s_k : kˣ),
        (∀ x : E, evalPolyUnit inclL₂ pU x = (U₂ (eΔ j).1 ((s : E) * x)).val) ∧
        (∀ x : E, evalPolyUnit inclL₂ pV x = (V₂ (eΔ j).1 ((s⁻¹ : Eˣ) * x)).val) ∧
        (∀ x : k, evalPolyUnit red₂ pU x = (U_R (eΔ j).1 ((s_k : k) * x)).val) ∧
        (∀ x : k, evalPolyUnit red₂ pV x = (V_R (eΔ j).1 ((s_k⁻¹ : kˣ).val * x)).val) := fun j =>
    pin_and_lift_root_pair hπ₂_irr OL₂.subtype L₂.subtype OL₂.subtype_injective L₂.subtype_injective
      (Valued.v (R := E)) (fun x => by
        show L₂.subtype (OL₂.subtype x) ∈ (Valued.v (R := E)).valuationSubring
        rw [← hval_OE]; exact x.2)
      (fun x hx => ⟨⟨x, by rw [hval_OE]; exact hx⟩, rfl⟩)
      red_OE' hred_OE'_ker hred_OE'_surj red₂ hred₂_ker_surj.1 (fun _ => rfl)
      ι_kd₂_OL₂ (red₂.comp ι_kd₂_OL₂) (fun _ => rfl)
      (fun z => by
        obtain ⟨a, ha⟩ := hred₂_ker_surj.2 z
        refine ⟨a, ha.trans ?_⟩
        change red_OE ⟨(e₂ (PowerSeries.C a)).val.val, _⟩ = red_OE ⟨a.1, _⟩
        exact congrArg red_OE (Subtype.ext (heC₂ a)))
      G₂'' R₂' w₂ R₂_pairs hR₂_data hM_G₂'' hM_R₂' J₂_OL₂ (fun _ => Iff.rfl) hJ₂_tf hunit_J₂
      (Ideal.map (MvPolynomial.map (redSub OE red_OE L₁)) J₂_OL₁)
      hfiber₂_eq.symm hvan_R₂'
      (fun g hg hle hlei => ⟨⟨matRedOE (Valued.v (R := E)) red_OE' g hle hlei, hred_G₂''_R₂' g hg hle hlei⟩, fun _ _ => rfl⟩)
      cols (fun i => MvPolynomial.map ι_1_2 (g_OL₁ i)) _ hg_mem₂ hD_span₂ hD_one₂ hjac_one₂
      (eΔ j).1 (β_fn (eΔ j).1) (hβ_fn _ (eΔ j).2) ht₂ htR
      (by simp only [p₂, (eΔ j).2, dite_true]; exact hp₂_c (eΔ j))
      (by simp only [pR, (eΔ j).2, dite_true]; exact hpR_c (eΔ j))
      (hFP₂ _ (eΔ j).2) (hFP_R _ (eΔ j).2)
  choose U₂_OL V₂_OL s₂ sk₂ hU₂_E hV₂_E hU₂_R_eq hV₂_R_eq using hlift_pairs
  have hU₂_R : ∀ j (x : k), evalPolyUnit red₂ (U₂_OL j) x ∈ R₂' := fun j x => by
    rw [hU₂_R_eq]; exact (U_R _ _).2
  have hV₂_R : ∀ j (x : k), evalPolyUnit red₂ (V₂_OL j) x ∈ R₂' := fun j x => by
    rw [hV₂_R_eq]; exact (V_R _ _).2
  -- Step 8: Build `ψ : G₁E ≃* G₂''` via `bipoly_equiv_of_across`.
  let U₁E_fn : (Fin r₂ → ℤ) → E → G₁E := fun α x =>
    if h : α ∈ Δ then ⟨evalPolyUnit ι_E (pU₁ (eΔ.symm ⟨α, h⟩)) x, hU₁_mem _ x⟩ else 1
  let V₁E_fn : (Fin r₂ → ℤ) → E → G₁E := fun α x =>
    if h : α ∈ Δ then ⟨evalPolyUnit ι_E (pV₁ (eΔ.symm ⟨α, h⟩)) x, hV₁_mem _ x⟩ else 1
  let U₂E_fn : (Fin r₂ → ℤ) → E → G₂'' := fun α x =>
    if h : α ∈ Δ then U₂ α ((s₂ (eΔ.symm ⟨α, h⟩) : E) * x) else 1
  let V₂E_fn : (Fin r₂ → ℤ) → E → G₂'' := fun α x =>
    if h : α ∈ Δ then V₂ α (((s₂ (eΔ.symm ⟨α, h⟩))⁻¹ : Eˣ).val * x) else 1
  let p₁E_s : (Fin r₂ → ℤ) → Matrix (Fin n) (Fin n) E := fun α =>
    if h : α ∈ Δ then (s₁ (eΔ.symm ⟨α, h⟩) : E) • p₁E α else 0
  let p₂E_s : (Fin r₂ → ℤ) → Matrix (Fin m) (Fin m) E := fun α =>
    if h : α ∈ Δ then (s₂ (eΔ.symm ⟨α, h⟩) : E) • p₂ α else 0
  have hFP₁E_fn : ∀ α ∈ Δ, PinFlag.FullPair T₁E w₁' α (β_fn α) (p₁E_s α) (U₁E_fn α) (V₁E_fn α) :=
    fun α hα => by
      have h1 : p₁E_s α = (s₁ (eΔ.symm ⟨α, hα⟩) : E) • p₁E α := by
        dsimp only [p₁E_s]; split_ifs
        rfl
      have h2 : U₁E_fn α = fun x => ⟨evalPolyUnit ι_E (pU₁ (eΔ.symm ⟨α, hα⟩)) x, hU₁_mem _ x⟩ :=
        funext fun x => by dsimp only [U₁E_fn]; split_ifs; rfl
      have h3 : V₁E_fn α = fun x => ⟨evalPolyUnit ι_E (pV₁ (eΔ.symm ⟨α, hα⟩)) x, hV₁_mem _ x⟩ :=
        funext fun x => by dsimp only [V₁E_fn]; split_ifs; rfl
      rw [h1, h2, h3]
      simpa only [Equiv.apply_symm_apply] using hFP₁E_raw (eΔ.symm ⟨α, hα⟩)
  have hFP₂E_fn : ∀ α ∈ Δ, PinFlag.FullPair T₂ w₂ α (β_fn α) (p₂E_s α) (U₂E_fn α) (V₂E_fn α) :=
    fun α hα => by
      have h1 : p₂E_s α = (s₂ (eΔ.symm ⟨α, hα⟩) : E) • p₂ α := by
        dsimp only [p₂E_s]; split_ifs
        rfl
      have h2 : U₂E_fn α = fun x => U₂ α ((s₂ (eΔ.symm ⟨α, hα⟩) : E) * x) :=
        funext fun x => by dsimp only [U₂E_fn]; split_ifs; rfl
      have h3 : V₂E_fn α = fun x => V₂ α (((s₂ (eΔ.symm ⟨α, hα⟩))⁻¹ : Eˣ).val * x) :=
        funext fun x => by dsimp only [V₂E_fn]; split_ifs; rfl
      rw [h1, h2, h3]
      exact fullPair_scale (hFP₂ α hα) (s₂ (eΔ.symm ⟨α, hα⟩))
  obtain ⟨ψ, fψ, hψ, hψ_f, hψ_h, hψ_T, hψ_U, hψ_V⟩ :=
    bipoly_equiv_of_across (p₁ := p₁E_s) (p₂ := p₂E_s) (U₁ := U₁E_fn) (V₁ := V₁E_fn) (U₂ := U₂E_fn) (V₂ := V₂E_fn)
      hM_G₁E' ht₁E hM_G₂'' ht₂
      (hΔ_all hM_G₁E' ht₁E).1 (hΔ_all hM_G₂'' ht₂).1
      (hΔ_all hM_G₁E' ht₁E).2 (hΔ_all hM_G₂'' ht₂).2 hβ_fn
      hFP₁E_fn hFP₂E_fn
  -- Step 9: Lift `S₁_fin` to `I₁_kd`, transport `G₁` to `G₁_k`, and run `CellBridgeB.cell_bridge_descent`!
  let lift_K0_poly : ∀ (f : MvPolynomial (Bool × Fin n × Fin n) K₀),
      (∀ μ, (ι_E (f.coeff μ)) ^ (p ^ (t * d₂)) = ι_E (f.coeff μ)) →
      MvPolynomial (Bool × Fin n × Fin n) kd₂ := fun f hf =>
    ∑ μ ∈ f.support, monomial μ ⟨ι_E (f.coeff μ), hf μ⟩
  have hS₁_pow : ∀ f ∈ S₁_fin, ∀ μ, (ι_E (f.coeff μ)) ^ (p ^ (t * d₂)) = ι_E (f.coeff μ) := fun f hf μ => by
    by_cases hμ : μ ∈ f.support
    · exact hS_pow _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hμ⟩))
    · rw [notMem_support_iff.mp hμ, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]
  let I₁_kd : Ideal (MvPolynomial (Bool × Fin n × Fin n) kd₂) :=
    Ideal.span (Set.range fun f : S₁_fin => lift_K0_poly f.1 (hS₁_pow f.1 f.2))
  have hmap_lift : ∀ (f : MvPolynomial (Bool × Fin n × Fin n) K₀)
      (hf : ∀ μ, (ι_E (f.coeff μ)) ^ (p ^ (t * d₂)) = ι_E (f.coeff μ)),
      MvPolynomial.map (inclL₂.comp ι_kd₂_OL₂) (lift_K0_poly f hf) = MvPolynomial.map ι_E f := fun f hf => by
    dsimp only [lift_K0_poly]; rw [map_sum]; conv_rhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => by simp [map_monomial]; rfl
  have hmap_lift_k : ∀ (f : MvPolynomial (Bool × Fin n × Fin n) K₀)
      (hf : ∀ μ, (ι_E (f.coeff μ)) ^ (p ^ (t * d₂)) = ι_E (f.coeff μ)),
      MvPolynomial.map (red₂.comp ι_kd₂_OL₂) (lift_K0_poly f hf) = MvPolynomial.map e_K0_K0.toRingHom f := fun f hf => by
    dsimp only [lift_K0_poly]; rw [map_sum]; conv_rhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => by simp only [map_monomial]; congr 1; exact he_kd_eq _ (hf μ)
  have hI₁_E : vanIdeal G₁E = Ideal.map (MvPolynomial.map (inclL₂.comp ι_kd₂_OL₂)) I₁_kd := by
    rw [hvan_G₁E, ← hS₁_span, Ideal.map_span, Ideal.map_span]; congr 1; ext q; constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨lift_K0_poly f (hS₁_pow f hf), ⟨⟨f, hf⟩, rfl⟩, hmap_lift f _⟩
    · rintro ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
      exact ⟨f, hf, (hmap_lift f _).symm⟩
  let G₁_k := G₁.map (Units.map e_K0_K0.toRingHom.mapMatrix.toMonoidHom)
  obtain ⟨hvan_G₁k, hG₁k_T, hG₁k_U', hG₁k_V', hG₁k_U0', hG₁k_V0', hG₁k_Un', hG₁k_Vn', hG₁k_dense'⟩ :=
    transport_G1_to_k e_K0_K0 G₁ w₁' R₂_pairs hM_G₁' ht₁ (hΔ_all hM_G₁' ht₁).1 (hΔ_all hM_G₁' ht₁).2
      hFP₁ eΔ pU₁ pV₁ hpU₁_id hpV₁_id
  have hI₁_k : vanIdeal G₁_k = Ideal.map (MvPolynomial.map (red₂.comp ι_kd₂_OL₂)) I₁_kd := by
    rw [hvan_G₁k, ← hS₁_span, Ideal.map_span, Ideal.map_span]; congr 1; ext q; constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨lift_K0_poly f (hS₁_pow f hf), ⟨⟨f, hf⟩, rfl⟩, hmap_lift_k f _⟩
    · rintro ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
      exact ⟨f, hf, (hmap_lift_k f _).symm⟩
  have hU_ev_eq : ∀ {S : Type} [Field S] (φ₀ : K₀ →+* S) (ψ₀ : kd₂ →+* S)
      (hcomp : ∀ (x : K₀) (hx : (ι_E x) ^ (p ^ (t * d₂)) = ι_E x), ψ₀ ⟨ι_E x, hx⟩ = φ₀ x)
      (j : Fin Δ.card) (x : S),
      evalPolyUnit ψ₀ (U₁_kd j) x = evalPolyUnit φ₀ (pU₁ j) x := fun φ₀ ψ₀ hcomp j x => by
    apply Units.ext; apply Matrix.ext; intro i l
    change Polynomial.eval₂ ψ₀ x ((U₁_kd j).val i l) = Polynomial.eval₂ φ₀ x ((pU₁ j).val i l)
    rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
    have hsupp : ((U₁_kd j).val i l).support = ((pU₁ j).val i l).support := by
      ext d; simp only [Polynomial.mem_support_iff, ne_eq]
      exact not_congr ⟨fun h0 => by
        have := congrArg (fun z : kd₂ => z.1) h0
        rw [hU₁_kd_val j i l d] at this
        exact ι_E.injective (this.trans (map_zero ι_E).symm),
        fun h0 => Subtype.ext (by rw [hU₁_kd_val j i l d, h0, map_zero]; rfl)⟩
    rw [hsupp]; refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have h1 := hU₁_kd_val j i l d
    have hpow' : (ι_E (((pU₁ j).val i l).coeff d)) ^ (p ^ (t * d₂)) = ι_E (((pU₁ j).val i l).coeff d) :=
      h1 ▸ (((U₁_kd j).val i l).coeff d).2
    rw [show ((U₁_kd j).val i l).coeff d = ⟨ι_E (((pU₁ j).val i l).coeff d), hpow'⟩ from Subtype.ext h1]
    exact hcomp _ hpow'
  have hV_ev_eq : ∀ {S : Type} [Field S] (φ₀ : K₀ →+* S) (ψ₀ : kd₂ →+* S)
      (hcomp : ∀ (x : K₀) (hx : (ι_E x) ^ (p ^ (t * d₂)) = ι_E x), ψ₀ ⟨ι_E x, hx⟩ = φ₀ x)
      (j : Fin Δ.card) (x : S),
      evalPolyUnit ψ₀ (V₁_kd j) x = evalPolyUnit φ₀ (pV₁ j) x := fun φ₀ ψ₀ hcomp j x => by
    apply Units.ext; apply Matrix.ext; intro i l
    change Polynomial.eval₂ ψ₀ x ((V₁_kd j).val i l) = Polynomial.eval₂ φ₀ x ((pV₁ j).val i l)
    rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
    have hsupp : ((V₁_kd j).val i l).support = ((pV₁ j).val i l).support := by
      ext d; simp only [Polynomial.mem_support_iff, ne_eq]
      exact not_congr ⟨fun h0 => by
        have := congrArg (fun z : kd₂ => z.1) h0
        rw [hV₁_kd_val j i l d] at this
        exact ι_E.injective (this.trans (map_zero ι_E).symm),
        fun h0 => Subtype.ext (by rw [hV₁_kd_val j i l d, h0, map_zero]; rfl)⟩
    rw [hsupp]; refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have h1 := hV₁_kd_val j i l d
    have hpow' : (ι_E (((pV₁ j).val i l).coeff d)) ^ (p ^ (t * d₂)) = ι_E (((pV₁ j).val i l).coeff d) :=
      h1 ▸ (((V₁_kd j).val i l).coeff d).2
    rw [show ((V₁_kd j).val i l).coeff d = ⟨ι_E (((pV₁ j).val i l).coeff d), hpow'⟩ from Subtype.ext h1]
    exact hcomp _ hpow'
  have hU₁E_eq : ∀ j x, evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (U₁_kd j) x = evalPolyUnit ι_E (pU₁ j) x :=
    hU_ev_eq ι_E (inclL₂.comp ι_kd₂_OL₂) (fun _ _ => rfl)
  have hV₁E_eq : ∀ j x, evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (V₁_kd j) x = evalPolyUnit ι_E (pV₁ j) x :=
    hV_ev_eq ι_E (inclL₂.comp ι_kd₂_OL₂) (fun _ _ => rfl)
  have hU₁k_eq : ∀ j x, evalPolyUnit (red₂.comp ι_kd₂_OL₂) (U₁_kd j) x = evalPolyUnit e_K0_K0.toRingHom (pU₁ j) x :=
    hU_ev_eq e_K0_K0.toRingHom (red₂.comp ι_kd₂_OL₂) he_kd_eq
  have hV₁k_eq : ∀ j x, evalPolyUnit (red₂.comp ι_kd₂_OL₂) (V₁_kd j) x = evalPolyUnit e_K0_K0.toRingHom (pV₁ j) x :=
    hV_ev_eq e_K0_K0.toRingHom (red₂.comp ι_kd₂_OL₂) he_kd_eq
  have hG₁E_T : ∀ s : Fin r₂ → Eˣ, torUnit w₁' s ∈ G₁E := fun s => by
    obtain ⟨g, hg, hge⟩ := hM_G₁E'.2.2.2.2.1 s; have : g = torUnit w₁' s := Units.ext hge; rwa [← this]
  have hG₁E_U : ∀ j x, evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (U₁_kd j) x ∈ G₁E := fun j x => by
    rw [hU₁E_eq]; exact (by simpa [U₁E_fn, (eΔ j).2] using (U₁E_fn (eΔ j).1 x).2)
  have hG₁E_V : ∀ j x, evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (V₁_kd j) x ∈ G₁E := fun j x => by
    rw [hV₁E_eq]; exact (by simpa [V₁E_fn, (eΔ j).2] using (V₁E_fn (eΔ j).1 x).2)
  have hG₂E_T : ∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈ G₂'' := fun s => by
    obtain ⟨g, hg, hge⟩ := hM_G₂''.2.2.2.2.1 s; have : g = torUnit w₂ s := Units.ext hge; rwa [← this]
  have hR₂_T : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂' := fun s => by
    obtain ⟨g, hg, hge⟩ := hM_R₂'.2.2.2.2.1 s; have : g = torUnit w₂ s := Units.ext hge; rwa [← this]
  have hG₂E_U0 : ∀ j, evalPolyUnit inclL₂ (U₂_OL j) 0 = 1 := fun j => by
    rw [hU₂_E, mul_zero]; exact (hFP₂ _ (eΔ j).2).pos.2.1
  have hG₂E_V0 : ∀ j, evalPolyUnit inclL₂ (V₂_OL j) 0 = 1 := fun j => by
    rw [hV₂_E, mul_zero]; exact (hFP₂ _ (eΔ j).2).neg.2.1
  have hG₂E_U_add : ∀ j (a b : E), evalPolyUnit inclL₂ (U₂_OL j) (a + b) =
      evalPolyUnit inclL₂ (U₂_OL j) a * evalPolyUnit inclL₂ (U₂_OL j) b := fun j a b => by
    rw [hU₂_E, hU₂_E, hU₂_E, mul_add]
    exact (hFP₂ _ (eΔ j).2).pos.2.2.1 _ _
  have hG₂E_V_add : ∀ j (a b : E), evalPolyUnit inclL₂ (V₂_OL j) (a + b) =
      evalPolyUnit inclL₂ (V₂_OL j) a * evalPolyUnit inclL₂ (V₂_OL j) b := fun j a b => by
    rw [hV₂_E, hV₂_E, hV₂_E, mul_add]
    exact (hFP₂ _ (eΔ j).2).neg.2.2.1 _ _
  have hG₂E_Un : ∀ j x, (evalPolyUnit inclL₂ (U₂_OL j) x)⁻¹ = evalPolyUnit inclL₂ (U₂_OL j) (-x) := fun j x =>
    evalPolyUnit_zero_neg inclL₂ (U₂_OL j) (hG₂E_U0 j) (hG₂E_U_add j) x
  have hG₂E_Vn : ∀ j x, (evalPolyUnit inclL₂ (V₂_OL j) x)⁻¹ = evalPolyUnit inclL₂ (V₂_OL j) (-x) := fun j x =>
    evalPolyUnit_zero_neg inclL₂ (V₂_OL j) (hG₂E_V0 j) (hG₂E_V_add j) x
  have hR₂_U0_n : ∀ j, evalPolyUnit red₂ (U₂_OL j) 0 = 1 ∧
      ∀ x : k, (evalPolyUnit red₂ (U₂_OL j) x)⁻¹ = evalPolyUnit red₂ (U₂_OL j) (-x) := fun j =>
    evalPolyUnit_red_zero_neg inclL₂ (L₂.subtype_injective.comp OL₂.subtype_injective) red₂
      (U₂_OL j) (hG₂E_U0 j) (hG₂E_U_add j)
  have hR₂_V0_n : ∀ j, evalPolyUnit red₂ (V₂_OL j) 0 = 1 ∧
      ∀ x : k, (evalPolyUnit red₂ (V₂_OL j) x)⁻¹ = evalPolyUnit red₂ (V₂_OL j) (-x) := fun j =>
    evalPolyUnit_red_zero_neg inclL₂ (L₂.subtype_injective.comp OL₂.subtype_injective) red₂
      (V₂_OL j) (hG₂E_V0 j) (hG₂E_V_add j)
  have hR₂_U0 : ∀ j, evalPolyUnit red₂ (U₂_OL j) 0 = 1 := fun j => (hR₂_U0_n j).1
  have hR₂_V0 : ∀ j, evalPolyUnit red₂ (V₂_OL j) 0 = 1 := fun j => (hR₂_V0_n j).1
  have hR₂_Un : ∀ j x, (evalPolyUnit red₂ (U₂_OL j) x)⁻¹ = evalPolyUnit red₂ (U₂_OL j) (-x) := fun j => (hR₂_U0_n j).2
  have hR₂_Vn : ∀ j x, (evalPolyUnit red₂ (V₂_OL j) x)⁻¹ = evalPolyUnit red₂ (V₂_OL j) (-x) := fun j => (hR₂_V0_n j).2
  have hL₂_frac : ∀ x : L₂, ∃ a b : OL₂, b ≠ 0 ∧ x = OL₂.subtype a / OL₂.subtype b := fun x => by
    by_cases hmem : x.val ∈ OE
    · exact ⟨⟨x, hmem⟩, 1, one_ne_zero, by simp⟩
    · have hinv : x.val⁻¹ ∈ OE := by
        rw [hval_OE] at hmem ⊢; change Valued.v (R := E) x.val⁻¹ ≤ 1
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.mp hmem).le
      have hx0 : x ≠ 0 := fun h0 => hmem (h0 ▸ OE.zero_mem)
      exact ⟨1, ⟨x⁻¹, hinv⟩, fun h0 => inv_ne_zero hx0 (congrArg Subtype.val h0), by simp⟩
  have hdense_G₁E : ∀ q : MvPolynomial (Bool × Fin n × Fin n) E,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₁' s} ∪
         {g | ∃ j x, g = evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (U₁_kd j) x ∨
                     g = evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (V₁_kd j) x}),
        eval (matPt g) q = 0) → q ∈ vanIdeal G₁E := fun q hq => fun g hg =>
    PinDense.density hM_G₁E' ht₁E ⟨H_ht, (hΔ_all hM_G₁E' ht₁E).1, fun a => ((hΔ_all hM_G₁E' ht₁E).2 a).mpr⟩
      hFP₁E_fn q
      (fun x hx => by
        let S_E := Subgroup.closure
          ({g | ∃ s, g = torUnit w₁' s} ∪
           {g | ∃ j x, g = evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (U₁_kd j) x ∨
                       g = evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (V₁_kd j) x})
        let K_pre : Subgroup G₁E :=
          { carrier := {y : G₁E | y.val ∈ S_E}
            one_mem' := S_E.one_mem
            mul_mem' := fun ha hb => S_E.mul_mem ha hb
            inv_mem' := fun ha => S_E.inv_mem ha }
        have hle : Subgroup.closure (PinRigidity.generators (PinRigidity.TSet G₁E w₁') Δ U₁E_fn V₁E_fn) ≤ K_pre :=
          (Subgroup.closure_le _).mpr fun y hy => by
            rcases hy with ⟨s, hs⟩ | ⟨a, ha, t0, rfl | rfl⟩
            · exact Subgroup.subset_closure (Or.inl ⟨s, Units.ext hs⟩)
            · refine Subgroup.subset_closure (Or.inr ⟨eΔ.symm ⟨a, ha⟩, t0, Or.inl ?_⟩)
              rw [hU₁E_eq]; simp [U₁E_fn, ha]
            · refine Subgroup.subset_closure (Or.inr ⟨eΔ.symm ⟨a, ha⟩, t0, Or.inr ?_⟩)
              rw [hV₁E_eq]; simp [V₁E_fn, ha]
        exact hq x.val (hle hx)) ⟨g, hg⟩
  have hdense_G₂E : ∀ q : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₂ s} ∪
         {g | ∃ j x, g = evalPolyUnit inclL₂ (U₂_OL j) x ∨
                     g = evalPolyUnit inclL₂ (V₂_OL j) x}),
        eval (matPt g) q = 0) → q ∈ vanIdeal G₂'' := fun q hq => fun g hg =>
    PinDense.density hM_G₂'' ht₂ ⟨H_ht, (hΔ_all hM_G₂'' ht₂).1, fun a => ((hΔ_all hM_G₂'' ht₂).2 a).mpr⟩
      hFP₂E_fn q
      (fun x hx => by
        let S_E := Subgroup.closure
          ({g | ∃ s, g = torUnit w₂ s} ∪
           {g | ∃ j x, g = evalPolyUnit inclL₂ (U₂_OL j) x ∨
                       g = evalPolyUnit inclL₂ (V₂_OL j) x})
        let K_pre : Subgroup G₂'' :=
          { carrier := {y : G₂'' | y.val ∈ S_E}
            one_mem' := S_E.one_mem
            mul_mem' := fun ha hb => S_E.mul_mem ha hb
            inv_mem' := fun ha => S_E.inv_mem ha }
        have hle : Subgroup.closure (PinRigidity.generators (PinRigidity.TSet G₂'' w₂) Δ U₂E_fn V₂E_fn) ≤ K_pre :=
          (Subgroup.closure_le _).mpr fun y hy => by
            rcases hy with ⟨s, hs⟩ | ⟨a, ha, t0, rfl | rfl⟩
            · exact Subgroup.subset_closure (Or.inl ⟨s, Units.ext hs⟩)
            · refine Subgroup.subset_closure (Or.inr ⟨eΔ.symm ⟨a, ha⟩, t0, Or.inl ?_⟩)
              simp only [U₂E_fn, ha, dite_true]; rw [hU₂_E]; simp [Equiv.apply_symm_apply]
            · refine Subgroup.subset_closure (Or.inr ⟨eΔ.symm ⟨a, ha⟩, t0, Or.inr ?_⟩)
              simp only [V₂E_fn, ha, dite_true]; rw [hV₂_E]; simp [Equiv.apply_symm_apply]
        exact hq x.val (hle hx)) ⟨g, hg⟩
  have hdense_R₂ : ∀ q : MvPolynomial (Bool × Fin m × Fin m) k,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₂ s} ∪
         {g | ∃ j x, g = evalPolyUnit red₂ (U₂_OL j) x ∨
                     g = evalPolyUnit red₂ (V₂_OL j) x}),
        eval (matPt g) q = 0) → q ∈ vanIdeal R₂' := fun q hq => fun g hg => by
    let U₂R_fn : (Fin r₂ → ℤ) → k → R₂' := fun α x =>
      if h : α ∈ Δ then U_R α ((sk₂ (eΔ.symm ⟨α, h⟩) : k) * x) else 1
    let V₂R_fn : (Fin r₂ → ℤ) → k → R₂' := fun α x =>
      if h : α ∈ Δ then V_R α (((sk₂ (eΔ.symm ⟨α, h⟩))⁻¹ : kˣ).val * x) else 1
    let pR_s : (Fin r₂ → ℤ) → Matrix (Fin m) (Fin m) k := fun α =>
      if h : α ∈ Δ then (sk₂ (eΔ.symm ⟨α, h⟩) : k) • pR α else 0
    have hFP₂R_fn : ∀ α ∈ Δ, PinFlag.FullPair TR w₂ α (β_fn α) (pR_s α) (U₂R_fn α) (V₂R_fn α) :=
      fun α hα => by
        have h1 : pR_s α = (sk₂ (eΔ.symm ⟨α, hα⟩) : k) • pR α := by
          dsimp only [pR_s]; split_ifs
          rfl
        have h2 : U₂R_fn α = fun x => U_R α ((sk₂ (eΔ.symm ⟨α, hα⟩) : k) * x) :=
          funext fun x => by dsimp only [U₂R_fn]; split_ifs; rfl
        have h3 : V₂R_fn α = fun x => V_R α (((sk₂ (eΔ.symm ⟨α, hα⟩))⁻¹ : kˣ).val * x) :=
          funext fun x => by dsimp only [V₂R_fn]; split_ifs; rfl
        rw [h1, h2, h3]
        exact fullPair_scale (hFP_R α hα) (sk₂ (eΔ.symm ⟨α, hα⟩))
    exact PinDense.density hM_R₂' htR ⟨H_ht, (hΔ_all hM_R₂' htR).1, fun a => ((hΔ_all hM_R₂' htR).2 a).mpr⟩
      hFP₂R_fn q
      (fun x hx => by
        let S_k := Subgroup.closure
          ({g | ∃ s, g = torUnit w₂ s} ∪
           {g | ∃ j x, g = evalPolyUnit red₂ (U₂_OL j) x ∨
                       g = evalPolyUnit red₂ (V₂_OL j) x})
        let K_pre : Subgroup R₂' :=
          { carrier := {y : R₂' | y.val ∈ S_k}
            one_mem' := S_k.one_mem
            mul_mem' := fun ha hb => S_k.mul_mem ha hb
            inv_mem' := fun ha => S_k.inv_mem ha }
        have hle : Subgroup.closure (PinRigidity.generators (PinRigidity.TSet R₂' w₂) Δ U₂R_fn V₂R_fn) ≤ K_pre :=
          (Subgroup.closure_le _).mpr fun y hy => by
            rcases hy with ⟨s, hs⟩ | ⟨a, ha, t0, rfl | rfl⟩
            · exact Subgroup.subset_closure (Or.inl ⟨s, Units.ext hs⟩)
            · refine Subgroup.subset_closure (Or.inr ⟨eΔ.symm ⟨a, ha⟩, t0, Or.inl ?_⟩)
              simp only [U₂R_fn, ha, dite_true]; rw [hU₂_R_eq]; simp [Equiv.apply_symm_apply]
            · refine Subgroup.subset_closure (Or.inr ⟨eΔ.symm ⟨a, ha⟩, t0, Or.inr ?_⟩)
              simp only [V₂R_fn, ha, dite_true]; rw [hV₂_R_eq]; simp [Equiv.apply_symm_apply]
        exact hq x.val (hle hx)) ⟨g, hg⟩
  obtain ⟨f_c, h_c, hf_c_eq, hh_c_eq, -, -⟩ :=
    cell_bridge_descent OL₂.subtype L₂.subtype OL₂.subtype_injective L₂.subtype_injective
      hL₂_frac hπ₂_irr red₂ hred₂_ker_surj.1 ι_kd₂_OL₂ (red₂.comp ι_kd₂_OL₂) (fun _ => rfl)
      (fun z => by
        obtain ⟨a, ha⟩ := hred₂_ker_surj.2 z
        refine ⟨a, ha.trans ?_⟩
        exact congrArg red_OE (Subtype.ext (heC₂ a)))
      G₁E G₁_k I₁_kd hI₁_E hI₁_k w₁' U₁_kd V₁_kd hG₁E_T hG₁E_U hG₁E_V
      (fun j => by rw [hU₁E_eq]; simpa [U₁E_fn, (eΔ j).2] using (hFP₁E_raw j).pos.2.1)
      (fun j => by rw [hV₁E_eq]; simpa [V₁E_fn, (eΔ j).2] using (hFP₁E_raw j).neg.2.1)
      (fun j x => evalPolyUnit_zero_neg _ _ (by rw [hU₁E_eq]; simpa using (hFP₁E_raw j).pos.2.1)
        (fun a b => by rw [hU₁E_eq, hU₁E_eq, hU₁E_eq]; exact (hFP₁E_raw j).pos.2.2.1 a b) x)
      (fun j x => evalPolyUnit_zero_neg _ _ (by rw [hV₁E_eq]; simpa using (hFP₁E_raw j).neg.2.1)
        (fun a b => by rw [hV₁E_eq, hV₁E_eq, hV₁E_eq]; exact (hFP₁E_raw j).neg.2.2.1 a b) x)
      hdense_G₁E hG₁k_T
      (fun j x => by rw [hU₁k_eq]; exact hG₁k_U' j x)
      (fun j x => by rw [hV₁k_eq]; exact hG₁k_V' j x)
      (fun j => by rw [hU₁k_eq]; exact hG₁k_U0' j)
      (fun j => by rw [hV₁k_eq]; exact hG₁k_V0' j)
      (fun j x => by rw [hU₁k_eq, hU₁k_eq]; exact hG₁k_Un' j x)
      (fun j x => by rw [hV₁k_eq, hV₁k_eq]; exact hG₁k_Vn' j x)
      (fun q hq => hG₁k_dense' q (by simpa only [hU₁k_eq, hV₁k_eq] using hq))
      G₂'' R₂' J₂_OL₂ (fun _ => Iff.rfl) hJ₂_E (hvan_R₂'.trans hfiber₂_eq.symm)
      w₂ U₂_OL V₂_OL hG₂E_T
      (fun j x => by rw [hU₂_E]; exact (U₂ _ _).2)
      (fun j x => by rw [hV₂_E]; exact (V₂ _ _).2)
      hG₂E_U0 hG₂E_V0 hG₂E_Un hG₂E_Vn hdense_G₂E
      hR₂_T hU₂_R hV₂_R hR₂_U0 hR₂_V0 hR₂_Un hR₂_Vn hdense_R₂
      ψ (fun i => ⟨fψ i, fun x => hψ_f x i⟩) (fun i => ⟨hψ i, fun y => hψ_h y i⟩)
      (fun s => Units.ext (hψ_T s ⟨torUnit w₁' s, hG₁E_T s⟩ rfl))
      (fun j x => by
        rw [hU₂_E]; have := hψ_U (eΔ j).1 (eΔ j).2 x
        have hj_eq : eΔ.symm ⟨(eΔ j).1, (eΔ j).2⟩ = j := by
          rw [show (⟨(eΔ j).1, (eΔ j).2⟩ : Δ) = eΔ j from Subtype.ext rfl, eΔ.symm_apply_apply]
        simp only [U₁E_fn, U₂E_fn, (eΔ j).2, dite_true, hj_eq] at this
        have harg : (⟨evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (U₁_kd j) x, hG₁E_U j x⟩ : G₁E) =
            ⟨evalPolyUnit ι_E (pU₁ j) x, hU₁_mem j x⟩ :=
          Subtype.ext (hU₁E_eq j x)
        rw [harg]
        exact congrArg Subtype.val this)
      (fun j x => by
        rw [hV₂_E]; have := hψ_V (eΔ j).1 (eΔ j).2 x
        have hj_eq : eΔ.symm ⟨(eΔ j).1, (eΔ j).2⟩ = j := by
          rw [show (⟨(eΔ j).1, (eΔ j).2⟩ : Δ) = eΔ j from Subtype.ext rfl, eΔ.symm_apply_apply]
        simp only [V₁E_fn, V₂E_fn, (eΔ j).2, dite_true, hj_eq] at this
        have harg : (⟨evalPolyUnit (inclL₂.comp ι_kd₂_OL₂) (V₁_kd j) x, hG₁E_V j x⟩ : G₁E) =
            ⟨evalPolyUnit ι_E (pV₁ j) x, hV₁_mem j x⟩ :=
          Subtype.ext (hV₁E_eq j x)
        rw [harg]
        exact congrArg Subtype.val this)
  -- Step 10: Conjugate `ψ.symm` back by `b₁_OL₂` and `u_c₂ := um ι_1_2 u_c₁`!
  let u_c₂ : (Matrix (Fin m) (Fin m) OL₂)ˣ := um ι_1_2 u_c₁
  have huc₂_E : um inclL₂ u_c₂ = um inclL₁ u_c₁ := by dsimp only [u_c₂]; rw [um_comp]; rfl
  obtain ⟨e, he_poly, he_symm_poly, f_out, h_out, hf_out, hh_out⟩ :=
    conj_bipoly_out inclL₂ b₁_OL₂ u_c₂ (um ι_E b₁) hb₁_val (um inclL₁ u_c₁) huc₂_E
      P G₁E G₂' G₂'' hP_eq hG₂''_eq φ f_E h_E hφ_f hφ_h ψ fψ hψ hψ_f hψ_h f_c h_c hh_c_eq hf_c_eq
  exact ⟨e, d₂, hd₂_pos, he_poly, he_symm_poly, f_out, h_out, hf_out, hh_out⟩

end
end V4UMPA

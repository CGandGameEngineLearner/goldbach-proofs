-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLiftF.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 aba674fd1b89476eaf71a4a4c1e15d0881b728aebbf96ff7e98f2d90d573169f.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftE

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

def mkHomJ {E D : Type} [Field E] [Field D]
    (i_D_E : D →+* E) (OE : ValuationSubring E) (O : Subring D)
    (hO_eq : O = (OE.comap i_D_E).toSubring) (S : Set E) (hS : Set.range i_D_E ⊆ S) :
    O →+* OE.comap (Subfield.closure S).subtype where
  toFun x := ⟨⟨i_D_E x.1, Subfield.subset_closure (hS ⟨x.1, rfl⟩)⟩,
    (show x.1 ∈ OE.comap i_D_E from hO_eq ▸ x.2)⟩
  map_one' := Subtype.ext (Subtype.ext (map_one i_D_E))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul i_D_E a.1 b.1))
  map_zero' := Subtype.ext (Subtype.ext (map_zero i_D_E))
  map_add' a b := Subtype.ext (Subtype.ext (map_add i_D_E a.1 b.1))

private lemma lift_finite_tail
    {p m r₂ c d'' N' : ℕ} [Fact p.Prime] (hd''_pos : 0 < d'')
    {E K₀ kd'' OL'' L'' k : Type} [Field E] [Field K₀] [Field kd'']
    [CommRing OL''] [IsDomain OL''] [IsDiscreteValuationRing OL'']
    [IsAdicComplete (maximalIdeal OL'') OL''] [Field L''] [Field k] [CharP k p] [IsAlgClosed k]
    (i_OL_L : OL'' →+* L'') (i_L_E : L'' →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    (e_K0 : K₀ ≃+* k)
    (ι_kd_K0 : kd'' →+* K₀) (ι_kd_OL : kd'' →+* OL'') (ι_kd_k : kd'' →+* k)
    (red'' : OL'' →+* k)
    (hι_eq : ∀ z : kd'', ι_kd_k z = e_K0 (ι_kd_K0 z))
    (hcomm : ∀ z : kd'', red'' (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL'', ∃ a : kd'', red'' z = ι_kd_k a)
    (π'' : OL'') (hπ_irr : Irreducible π'')
    (hred_ker : ∀ x : OL'', red'' x = 0 ↔ π'' ∣ x)
    (hN'_pos : 0 < N') (hN'_cop : Nat.Coprime N' p)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J'' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL''))
    (hJ''_iff : ∀ f, f ∈ J'' ↔ ∀ g ∈ G₂, eval₂ (i_L_E.comp i_OL_L) (matPtL g) f = 0)
    (hG₂_cut'' : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J'', eval₂ (i_L_E.comp i_OL_L) (matPtL g) f = 0)
    (hJ''_tf : ∀ f, C π'' * f ∈ J'' → f ∈ J'')
    (hunit'' : ∀ q ∈ unitEqs OL'' m, q ∈ J'')
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber'' : fiber = Ideal.map (MvPolynomial.map red'') J'')
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂ ↔ ∀ q ∈ fiber, eval (matPtL g) q = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hT_in_R₂ : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL'' : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL'')
    (D_OL'' : MvPolynomial (Bool × Fin m × Fin m) OL'')
    (g_kd'' : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd'')
    (D_kd'' : MvPolynomial (Bool × Fin m × Fin m) kd'')
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (hg_fib : ∀ i, g_k i ∈ fiber)
    (hg_mem'' : ∀ i, g_OL'' i ∈ J'')
    (hg_map'' : ∀ i, MvPolynomial.map red'' (g_OL'' i) = MvPolynomial.map ι_kd_k (g_kd'' i))
    (hD_map'' : MvPolynomial.map red'' D_OL'' = MvPolynomial.map ι_kd_k D_kd'')
    (hg_kd_map : ∀ i, MvPolynomial.map ι_kd_k (g_kd'' i) = g_k i)
    (hD_kd_map : MvPolynomial.map ι_kd_k D_kd'' = D_k)
    (hD_span_k : ∀ h ∈ fiber, ∃ M, D_k ^ M * h ∈ Ideal.span (Set.range g_k))
    (ζ'' : kd''ˣ) (hζ''_pow : ζ'' ^ N' = 1) (ζ'_k : kˣ)
    (hζ''_k : Units.map ι_kd_k.toMonoidHom ζ'' = ζ'_k)
    (wOf : (Fin r₂ → ZMod N') → (Matrix (Fin m) (Fin m) k)ˣ)
    (hwOf_R : ∀ g, wOf g ∈ R₂)
    (hwOf_D : ∀ g, eval (matPtL (wOf g)) D_k ≠ 0)
    (hwOf_j : ∀ g, eval (matPtL (wOf g)) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0)
    (hwyOf_D : ∀ g, eval (matPtL (wOf g * torUnit w₂ (fun a => ζ'_k ^ (g a).val))) D_k ≠ 0)
    (hwyOf_j : ∀ g, eval (matPtL (wOf g * torUnit w₂ (fun a => ζ'_k ^ (g a).val)))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0)
    (hmem_v : ∀ g i j, ∃ z : kd'', ι_kd_K0 z = e_K0.symm ((wOf g).val i j))
    (hmem_i : ∀ g i j, ∃ z : kd'', ι_kd_K0 z = e_K0.symm ((wOf g).inv i j)) :
    ∃ ρ' : Multiplicative (Fin r₂ → ZMod N') →* (Matrix (Fin m) (Fin m) OL'')ˣ,
      (∀ g, Units.map (i_L_E.comp i_OL_L).mapMatrix.toMonoidHom (ρ' g) ∈ G₂) ∧
      (∀ g : Fin r₂ → ZMod N', ∀ i j,
        red'' ((ρ' (Multiplicative.ofAdd g)).val i j) =
          (torUnit w₂ (fun a => ζ'_k ^ (g a).val)).val i j) ∧
      ((∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''),
        GmemOfIdeal π'' J'' (l + 1) (unitOneAdd (t := π'' ^ l)
          (by rw [hπ_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A) →
        gLieOfIdeal π'' J'' A) ∧
       (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''), gLieOfIdeal π'' J'' A →
        GmemOfIdeal π'' J'' (l + 1) (unitOneAdd (t := π'' ^ l)
          (by rw [hπ_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A))) := by
  choose lv hlv using hmem_v
  choose li hli using hmem_i
  have hι_K0_inj : Function.Injective ι_kd_K0 := fun a b hab =>
    ι_kd_k.injective (by rw [hι_eq, hι_eq, hab])
  let liftW : (g : Fin r₂ → ZMod N') → (Matrix (Fin m) (Fin m) kd'')ˣ := fun g =>
    ⟨Matrix.of fun i j => lv g i j,
     Matrix.of fun i j => li g i j,
     by ext i j; rw [Matrix.mul_apply]; apply hι_K0_inj
        simp only [Matrix.of_apply, map_sum, map_mul, hlv, hli]
        have heq := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) (wOf g).mul_inv
        have hinv := congrArg e_K0.symm heq
        rw [Matrix.mul_apply, map_sum] at hinv
        by_cases hij : i = j <;> simpa [map_mul, Matrix.one_apply, hij] using hinv,
     by ext i j; rw [Matrix.mul_apply]; apply hι_K0_inj
        simp only [Matrix.of_apply, map_sum, map_mul, hlv, hli]
        have heq := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) (wOf g).inv_mul
        have hinv := congrArg e_K0.symm heq
        rw [Matrix.mul_apply, map_sum] at hinv
        by_cases hij : i = j <;> simpa [map_mul, Matrix.one_apply, hij] using hinv⟩
  have hliftW_map : ∀ g, Units.map (ι_kd_k.mapMatrix.toMonoidHom) (liftW g) = wOf g := fun g =>
    Units.ext (Matrix.ext fun i j => (hι_eq _).trans ((congrArg e_K0 (hlv g i j)).trans (e_K0.apply_symm_apply _)))
  have hNu'' : IsUnit (N' : OL'') := isUnit_natCast_of_coprime hN'_cop red'' hred_ker hπ_irr
  have hw0_ex_kd : ∀ g : Fin r₂ → ZMod N', ∃ w₀ : (Matrix (Fin m) (Fin m) kd'')ˣ,
      (∀ i, eval (matPtL w₀) (g_kd'' i) = 0) ∧
      eval (matPtL w₀) D_kd'' ≠ 0 ∧
      eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd'' i)).det ≠ 0 ∧
      (∀ i, eval (matPtL (w₀ * torUnit w₂ (fun a => ζ'' ^ (g a).val))) (g_kd'' i) = 0) ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ'' ^ (g a).val))) D_kd'' ≠ 0 ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ'' ^ (g a).val)))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd'' i)).det ≠ 0 := fun g => by
    have hmap_pt : ∀ (x : (Matrix (Fin m) (Fin m) kd'')ˣ) (q0 : MvPolynomial (Bool × Fin m × Fin m) kd''),
        ι_kd_k (eval (matPtL x) q0) =
          eval (matPtL (Units.map (ι_kd_k.mapMatrix.toMonoidHom) x)) (MvPolynomial.map ι_kd_k q0) := fun x q0 => by
      rw [eval_map, show matPtL (Units.map (ι_kd_k.mapMatrix.toMonoidHom) x) = ι_kd_k ∘ matPtL x by
        funext ⟨bl, u, v⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]]
      have h := MvPolynomial.hom_eval₂ q0 (RingHom.id kd'') ι_kd_k (matPtL x)
      rwa [RingHom.comp_id] at h
    have htor : Units.map (ι_kd_k.mapMatrix.toMonoidHom) (torUnit w₂ (fun a => ζ'' ^ (g a).val)) =
        torUnit w₂ (fun a => ζ'_k ^ (g a).val) := by
      apply Units.ext; apply Matrix.ext; intro u v
      by_cases huv : u = v
      · subst huv
        change ι_kd_k ((Matrix.diagonal fun i => ((∏ x, (ζ'' ^ (g x).val) ^ w₂ i x : kd''ˣ) : kd'')) u u) =
          (Matrix.diagonal fun i => ((∏ x, (ζ'_k ^ (g x).val) ^ w₂ i x : kˣ) : k)) u u
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        change ι_kd_k (Units.coeHom kd'' (∏ a, (ζ'' ^ (g a).val) ^ w₂ u a)) =
          Units.coeHom k (∏ a, (ζ'_k ^ (g a).val) ^ w₂ u a)
        rw [map_prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hζval : ι_kd_k ζ''.val = ζ'_k.val := congrArg Units.val hζ''_k
        simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
          map_zpow₀, map_pow, hζval]
      · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ huv]
    refine ⟨liftW g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; apply ι_kd_k.injective
      rw [map_zero, hmap_pt, hliftW_map g, hg_kd_map i]
      exact (hR₂_cut _).mp (hwOf_R g) _ (hg_fib i)
    · intro h0; apply hwOf_D g
      rw [← hD_kd_map, ← hliftW_map g, ← hmap_pt, h0, map_zero]
    · intro h0; apply hwOf_j g
      have hdet_eq : eval (matPtL (wOf g)) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det =
          ι_kd_k (eval (matPtL (liftW g)) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd'' i)).det) := by
        rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]; congr 1; ext i j
        change eval (matPtL (wOf g)) (pderiv (cols j) (g_k i)) = ι_kd_k (eval (matPtL (liftW g)) (pderiv (cols j) (g_kd'' i)))
        rw [hmap_pt, hliftW_map g, ← MvPolynomial.pderiv_map, hg_kd_map i]
      rw [hdet_eq, h0, map_zero]
    · intro i; apply ι_kd_k.injective
      rw [map_zero, hmap_pt, map_mul, hliftW_map g, hg_kd_map i, htor]
      exact (hR₂_cut _).mp (R₂.mul_mem (hwOf_R g) (hT_in_R₂ _)) _ (hg_fib i)
    · intro h0; apply hwyOf_D g
      rw [← hD_kd_map, ← htor, ← hliftW_map g, ← map_mul, ← hmap_pt, h0, map_zero]
    · intro h0; apply hwyOf_j g
      have hdet_eq : eval (matPtL (wOf g * torUnit w₂ (fun a => ζ'_k ^ (g a).val)))
            (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det =
          ι_kd_k (eval (matPtL (liftW g * torUnit w₂ (fun a => ζ'' ^ (g a).val)))
            (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd'' i)).det) := by
        rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]; congr 1; ext i j
        change eval _ (pderiv (cols j) (g_k i)) = ι_kd_k (eval _ (pderiv (cols j) (g_kd'' i)))
        rw [hmap_pt, map_mul, hliftW_map g, htor, ← MvPolynomial.pderiv_map, hg_kd_map i]
      rw [hdet_eq, h0, map_zero]
  obtain ⟨ρ', hρ'_G, hρ'_red, hTang'⟩ :=
    lift_finite_torus_OL i_OL_L i_L_E hi_OL_L hi_L_E
      hπ_irr red'' hred_ker ι_kd_OL ι_kd_k hcomm hred_surj
      hN'_pos hNu'' G₂ J'' hJ''_iff hG₂_cut'' hJ''_tf hunit'' fiber hfiber''
      cols g_OL'' D_OL'' g_kd'' D_kd'' hg_mem'' hg_map'' hD_map''
      (fun h hh => by
        rw [hD_kd_map, show (fun i => MvPolynomial.map ι_kd_k (g_kd'' i)) = g_k from funext hg_kd_map]
        exact hD_span_k h hh)
      w₂ ζ'' hζ''_pow hw0_ex_kd
  exact ⟨ρ', hρ'_G, fun g i j => by rw [← hζ''_k]; exact hρ'_red g i j, hTang'⟩

lemma lift_finite_at
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E D κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field D] [Field κ] [CharP κ p] [Field k] [Algebra κ k] [CharP k p] [IsAlgClosed k] [IsAlgClosure κ k]
    (i_D_E : D →+* E) (hi_D_E : Function.Injective i_D_E)
    (OE : ValuationSubring E)
    (O : Subring D) (hO_eq : O = (OE.comap i_D_E).toSubring)
    (hκ_card : Nat.card κ = p ^ t)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (k₁_to_O : finSubfieldA E p t →+* O)
    (hk₁_val : ∀ z : finSubfieldA E p t, i_D_E (k₁_to_O z).1 = z.1)
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_k1 : ∀ z : finSubfieldA E p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (hd : 0 < d) (y : k),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (π : O) (hπ_irr : Irreducible π)
    (hdigit_O : ∀ x : O, ∃ (c : finSubfieldA E p t) (r : O), x = k₁_to_O c + π * r)
    (hOL_data : ∀ d : ℕ, 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : O →+* OL :=
        mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h)
      ∃ (e : PowerSeries (finSubfieldA E p (t * d)) ≃+* OL)
        (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL),
        Irreducible (j π) ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        (∀ z : finSubfieldA E p (t * d), (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = j π ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, i_D_E (c i) * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, i_D_E (c i) ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, i_D_E (c i) * (b i).val.val = 0 → ∀ i, c i = 0))
    {m r₂ c d : ℕ}
    (H : Type) (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (redO : O →+* k) (hredO_ker : ∀ x : O, redO x = 0 ↔ π ∣ x)
    (hredO_k1 : ∀ z : finSubfieldA E p t, redO (k₁_to_O z) = algebraMap κ k (e_k₁_κ z))
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (hunit_fib : ∀ q ∈ unitEqs k m, q ∈ fiber)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J, eval₂ (i_D_E.comp O.subtype) (matPtL g) f = 0)
    (hJ_E_iff : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => i_D_E (embD x z)) f = 0)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂ ↔ ∀ q ∈ fiber, eval (matPtL g) q = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hT_in_R₂ : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (hD_not : D_k ∉ fiber)
    (hD_span_k : ∀ h ∈ fiber, ∃ M, D_k ^ M * h ∈ Ideal.span (Set.range g_k))
    (hjac_not : (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ∉ fiber)
    (g_rep : Fin c → List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O))
    (hg_fib : ∀ i, g_k i ∈ fiber)
    (hg_rep_mem : ∀ i, ∀ pr ∈ g_rep i, pr.2 ∈ J)
    (hg_rep_eq : ∀ i, g_k i = ((g_rep i).map fun pr => pr.1 * MvPolynomial.map redO pr.2).sum)
    (hD_pow_d : ∀ d', d ∣ d' → ∀ μ, (D_k.coeff μ) ^ (p ^ (t * d')) = D_k.coeff μ)
    (hg_k_pow_d : ∀ d', d ∣ d' → ∀ i μ, ((g_k i).coeff μ) ^ (p ^ (t * d')) = (g_k i).coeff μ)
    (hg_pow_d : ∀ d', d ∣ d' → ∀ i, ∀ pr ∈ g_rep i, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d')) = pr.1.coeff μ)
    (d' : ℕ) (hd' : 0 < d') (hd_d' : d ∣ d') :
    let q := p ^ t
    let N' := q ^ d' - 1
      ∃ (d'' : ℕ) (hd'' : 0 < d'') (_ : d' ∣ d''),
        let L'' := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})
        let OL'' := OE.comap L''.subtype
        let j'' : O →+* OL'' :=
          mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h)
        let incl'' := L''.subtype.comp OL''.subtype
        let J'' := Ideal.map (MvPolynomial.map j'') J
        ∃ (ζ' : (finSubfieldA E p (t * d'))ˣ)
          (red'' : OL'' →+* k)
          (ζ'_OL'' : OL''ˣ) (ζ'_k : kˣ)
          (ρ' : Multiplicative (Fin r₂ → ZMod N') →* (Matrix (Fin m) (Fin m) OL'')ˣ)
          (_ : 0 < N') (_ : Nat.Coprime N' p)
          (_ : ζ' ^ N' = 1) (_ : ∀ s : ℕ, (ζ'.val.val) ^ s = 1 ↔ N' ∣ s)
          (_ : ζ'_OL''.val.val.val = ζ'.val.val)
          (_ : red'' (ζ'_OL''.val) = ζ'_k.val)
          (hπ''_l : Irreducible (j'' π))
          (hdvr_l : IsDiscreteValuationRing OL'')
          (_ : IsAdicComplete (maximalIdeal OL'') OL''),
          (∀ x : OL'', red'' x = 0 ↔ j'' π ∣ x) ∧
          (∀ x : OL'', ∀ (z : E) (hz : z ∈ finSubfieldA E p (t * d'')), x.val.val = z →
            red'' x = e_K0 ⟨z, ⟨d'', hd'', hz⟩⟩) ∧
          (∀ x : OL'', ∃ (z : E) (_ : z ∈ finSubfieldA E p (t * d'')) (c₀ r₀ : OL''),
            c₀.val.val = z ∧ x = c₀ + j'' π * r₀) ∧
          (∀ x : O, red'' (j'' x) = redO x) ∧
          (∀ g, Units.map (incl''.mapMatrix.toMonoidHom) (ρ' g) ∈ G₂) ∧
          (∀ g : Fin r₂ → ZMod N', ∀ i j,
            red'' ((ρ' (Multiplicative.ofAdd g)).val i j) =
              (torUnit w₂ (fun a => ζ'_k ^ (g a).val)).val i j) ∧
          (∀ f, f ∈ J'' ↔ ∀ g ∈ G₂, eval₂ incl'' (matPtL g) f = 0) ∧
          (∀ g : (Matrix (Fin m) (Fin m) E)ˣ, g ∈ G₂ ↔ ∀ f ∈ J'', eval₂ incl'' (matPtL g) f = 0) ∧
          (∀ f, C (j'' π) * f ∈ J'' → f ∈ J'') ∧
          ((∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''),
            GmemOfIdeal (j'' π) J'' (l + 1) (unitOneAdd (t := (j'' π) ^ l)
              (by rw [hπ''_l.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A) →
            gLieOfIdeal (j'' π) J'' A) ∧
           (∀ l (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''), gLieOfIdeal (j'' π) J'' A →
            GmemOfIdeal (j'' π) J'' (l + 1) (unitOneAdd (t := (j'' π) ^ l)
              (by rw [hπ''_l.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A))) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : Algebra.IsAlgebraic κ k := IsAlgClosure.isAlgebraic
  intro q N'
  obtain ⟨hN'_pos, hN'_cop, ζ', hζ'_pow, hζ'_ord⟩ := exists_prim_root_kd (E := E) ht hd'
  let ζ'_k : kˣ :=
    ⟨e_K0 ⟨ζ'.val.val, ⟨d', hd', ζ'.val.2⟩⟩,
     e_K0 ⟨ζ'.inv.val, ⟨d', hd', ζ'.inv.2⟩⟩,
     by rw [← map_mul]; exact (congrArg e_K0 (Subtype.ext (congrArg (fun x : finSubfieldA E p (t * d') => x.1) ζ'.val_inv))).trans (map_one e_K0),
     by rw [← map_mul]; exact (congrArg e_K0 (Subtype.ext (congrArg (fun x : finSubfieldA E p (t * d') => x.1) ζ'.inv_val))).trans (map_one e_K0)⟩
  have hw_ex : ∀ g : Fin r₂ → ZMod N', ∃ w₀ ∈ R₂,
      eval (matPtL w₀) D_k ≠ 0 ∧
      eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ'_k ^ (g a).val))) D_k ≠ 0 ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ'_k ^ (g a).val)))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 := fun g =>
    exists_smooth_bridge R₂ fiber hunit_fib hR₂_cut cols g_k D_k hD_not hjac_not _ (hT_in_R₂ _)
  choose wOf hwOf_R hwOf_D hwOf_j hwyOf_D hwyOf_j using hw_ex
  have hκ_fin : Finite κ := Nat.finite_of_card_ne_zero (by rw [hκ_card]; exact pow_ne_zero t hp.ne_zero)
  haveI : NeZero N' := ⟨hN'_pos.ne'⟩
  let S_w : Finset k := Finset.univ.biUnion fun g : Fin r₂ → ZMod N' =>
    Finset.univ.biUnion fun i : Fin m => Finset.univ.biUnion fun j : Fin m =>
      {(wOf g).val i j, (wOf g).inv i j}
  obtain ⟨d'', hd''_pos, hd'_d'', hSw_pow0⟩ :=
    exists_mult_d_pow_eqA hκ_fin d' hd' S_w (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
  have hSw_pow : ∀ z ∈ S_w, z ^ (p ^ (t * d'')) = z := fun z hz => by
    have := hSw_pow0 z hz; rwa [hκ_card, ← pow_mul] at this
  have hd_d'' : d ∣ d'' := dvd_trans hd_d' hd'_d''
  obtain ⟨red'', ι_kd_OL'', ι_kd_k'', g_OL'', D_OL'', g_kd'', D_kd'',
    hπ''_irr, hOL''_dvr, hOL''_comp, hred''_ker, hred''_j, hι''_val, hcomm'', hred''_surj,
    hι''_eq, hdigit'', hJ''_iff, hG₂_cut'', hJ''_tf, hfiber'', hg_kd_map, hD_kd_map, hg_map'', hD_map'',
    hg_mem'', hunit''⟩ :=
    build_ol_level ht i_D_E hi_D_E OE O hO_eq e_k₁_κ k₁_to_O hk₁_val e_K0 he_K0_k1 he_K0_symm
      π hπ_irr hdigit_O hOL_data H embD J hJ_iff redO hredO_ker hredO_k1 fiber hfiber_eq
      G₂ hG₂_cut hJ_E_iff g_k D_k g_rep hg_rep_mem hg_rep_eq d'' hd''_pos
      (hg_k_pow_d d'' hd_d'') (hg_pow_d d'' hd_d'') (hD_pow_d d'' hd_d'')
  let L'' := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})
  let OL'' := OE.comap L''.subtype
  letI : IsDiscreteValuationRing OL'' := hOL''_dvr
  letI : IsAdicComplete (maximalIdeal OL'') OL'' := hOL''_comp
  let kd'' := finSubfieldA E p (t * d'')
  have hζ'_in_kd'' : ∀ x : E, x ^ (p ^ (t * d')) = x → x ∈ kd'' := fun x hx => by
    change x ^ (p ^ (t * d'')) = x
    have hx1 : x ^ (q ^ d') = x := by rwa [show q ^ d' = p ^ (t * d') by rw [pow_mul]]
    have hx2 := pow_q_dvd_eq_self hd'_d'' hx1
    rwa [show q ^ d'' = p ^ (t * d'') by rw [pow_mul]] at hx2
  let ζ'' : kd''ˣ :=
    ⟨⟨ζ'.val.val, hζ'_in_kd'' _ ζ'.val.2⟩, ⟨ζ'.inv.val, hζ'_in_kd'' _ ζ'.inv.2⟩,
     Subtype.ext (congrArg (fun x : finSubfieldA E p (t * d') => x.1) ζ'.val_inv),
     Subtype.ext (congrArg (fun x : finSubfieldA E p (t * d') => x.1) ζ'.inv_val)⟩
  have hζ''_pow : ζ'' ^ N' = 1 :=
    Units.ext (Subtype.ext (congrArg (fun x : (finSubfieldA E p (t * d'))ˣ => x.val.val) hζ'_pow))
  have hζ''_k : Units.map ι_kd_k''.toMonoidHom ζ'' = ζ'_k :=
    Units.ext (hι''_eq ⟨ζ'.val.val, _⟩)
  let ι_kd_K0 : kd'' →+* constClosure E p t :=
    { toFun := fun x => ⟨x.1, ⟨d'', hd''_pos, x.2⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hmem_v : ∀ g i j, ∃ z : kd'', ι_kd_K0 z = e_K0.symm ((wOf g).val i j) := fun g i j =>
    ⟨⟨(e_K0.symm ((wOf g).val i j)).1, he_K0_symm d'' hd''_pos _ (hSw_pow _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩⟩⟩))⟩,
     Subtype.ext rfl⟩
  have hmem_i : ∀ g i j, ∃ z : kd'', ι_kd_K0 z = e_K0.symm ((wOf g).inv i j) := fun g i j =>
    ⟨⟨(e_K0.symm ((wOf g).inv i j)).1, he_K0_symm d'' hd''_pos _ (hSw_pow _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩⟩⟩))⟩,
     Subtype.ext rfl⟩
  obtain ⟨ρ', hρ'_G, hρ'_red, hTang'⟩ :=
    lift_finite_tail hd''_pos OL''.subtype L''.subtype OL''.subtype_injective L''.subtype_injective
      e_K0 ι_kd_K0 ι_kd_OL'' ι_kd_k'' red'' hι''_eq hcomm'' hred''_surj _ hπ''_irr hred''_ker
      hN'_pos hN'_cop G₂ (Ideal.map (MvPolynomial.map (mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h))) J)
      hJ''_iff hG₂_cut'' hJ''_tf hunit'' fiber hfiber'' R₂ hR₂_cut w₂ hT_in_R₂
      cols g_OL'' D_OL'' g_kd'' D_kd'' g_k D_k hg_fib hg_mem'' hg_map'' hD_map'' hg_kd_map hD_kd_map
      hD_span_k ζ'' hζ''_pow ζ'_k hζ''_k wOf hwOf_R hwOf_D hwOf_j hwyOf_D hwyOf_j hmem_v hmem_i
  exact ⟨d'', hd''_pos, hd'_d'', ζ', red'', Units.map ι_kd_OL''.toMonoidHom ζ'', ζ'_k, ρ',
    hN'_pos, hN'_cop, hζ'_pow, hζ'_ord, hι''_val ζ''.val, (hcomm'' ζ''.val).trans (congrArg Units.val hζ''_k),
    hπ''_irr, hOL''_dvr, hOL''_comp, hred''_ker,
    fun x z hz hxz => by
      have hx : x = ι_kd_OL'' ⟨z, hz⟩ := Subtype.ext (Subtype.ext (hxz.trans (hι''_val ⟨z, hz⟩).symm))
      rw [hx, hcomm'', hι''_eq],
    fun x => by
      obtain ⟨c₀, r₀, hx⟩ := hdigit'' x
      exact ⟨c₀.1, c₀.2, ι_kd_OL'' c₀, r₀, hι''_val c₀, hx⟩,
    hred''_j, hρ'_G, hρ'_red, hJ''_iff, hG₂_cut'', hJ''_tf, hTang'⟩

/-- Helper: given `J` over `O` with prime special fiber `fiber` over `k = AlgebraicClosure κ`
cutting out `R₂ ≤ GL_m(k)` with torus `w₂`, find `d > 0` (multiple of `d₀`) and `u ∈ GL_m(OL_d)`
reducing to `1` over `k` such that `G₂' := u * G₂ * u⁻¹` contains `torUnit w₂ t` for ALL
`t : Fin r₂ → Eˣ`, while keeping the EXACT same special fiber `R₂` and prime ideal `fiber`! -/
lemma eval₂_comp_incl {A B E : Type} [CommRing A] [CommRing B] [Field E] {m : ℕ}
    (ι : A →+* B) (iA : A →+* E) (iB : B →+* E) (hiB : Function.Injective iB)
    (hcomp : ∀ x : A, iB (ι x) = iA x)
    (x : (Matrix (Fin m) (Fin m) A)ˣ)
    (f : MvPolynomial (Bool × Fin m × Fin m) B)
    (h0 : MvPolynomial.eval₂ iB (matPtL (Units.map iA.mapMatrix.toMonoidHom x)) f = 0) :
    MvPolynomial.eval₂ (RingHom.id B) (matPtL (Units.map ι.mapMatrix.toMonoidHom x)) f = 0 := by
  apply (map_eq_zero_iff iB hiB).mp
  have h1 := MvPolynomial.hom_eval₂ f (RingHom.id B) iB (matPtL (Units.map ι.mapMatrix.toMonoidHom x))
  rw [RingHom.comp_id] at h1
  refine h1.trans ?_
  have hpt : (fun i => iB (matPtL (Units.map ι.mapMatrix.toMonoidHom x) i)) =
      matPtL (Units.map iA.mapMatrix.toMonoidHom x) :=
    funext fun ⟨bl, a, b⟩ => by cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply, hcomp]
  change MvPolynomial.eval₂ iB (fun i => iB (matPtL (Units.map ι.mapMatrix.toMonoidHom x) i)) f = 0
  rwa [hpt]

lemma eval₂_self_incl {B E : Type} [CommRing B] [Field E] {m : ℕ}
    (iB : B →+* E) (hiB : Function.Injective iB)
    (x : (Matrix (Fin m) (Fin m) B)ˣ)
    (f : MvPolynomial (Bool × Fin m × Fin m) B)
    (h0 : MvPolynomial.eval₂ iB (matPtL (Units.map iB.mapMatrix.toMonoidHom x)) f = 0) :
    MvPolynomial.eval₂ (RingHom.id B) (matPtL x) f = 0 := by
  apply (map_eq_zero_iff iB hiB).mp
  have h1 := MvPolynomial.hom_eval₂ f (RingHom.id B) iB (matPtL x)
  rw [RingHom.comp_id] at h1
  refine h1.trans ?_
  have hpt : (fun i => iB (matPtL x i)) = matPtL (Units.map iB.mapMatrix.toMonoidHom x) :=
    funext fun ⟨bl, a, b⟩ => by cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
  change MvPolynomial.eval₂ iB (fun i => iB (matPtL x i)) f = 0
  rwa [hpt]

lemma pow_mod_of_pow_eq_one {G : Type} [Group G] {g : G} {N m : ℕ}
    (hg : g ^ N = 1) : g ^ Nat.mod m N = g ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m N]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]; rfl

lemma isUnit_card_mult_zmod {A : Type} [CommRing A] {N₁ r₂ : ℕ} [NeZero N₁]
    (h : IsUnit (N₁ : A)) : IsUnit (Fintype.card (Multiplicative (Fin r₂ → ZMod N₁)) : A) := by
  have hc : Fintype.card (Multiplicative (Fin r₂ → ZMod N₁)) = N₁ ^ r₂ := by
    rw [Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hc, Nat.cast_pow]; exact h.pow r₂


end
end V4UMPA

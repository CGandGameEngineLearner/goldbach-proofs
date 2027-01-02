-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchB.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 05531d459e7b6041dbdd8d654c170c5b01dfc76b95b109f8dcd7c5899728cd97.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatch
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelTurns
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelRays
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.FlagTurns
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SeparableTorusRootExtraction

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Extract a split reductive matrix model `(b, r, w, D)` from a Zariski-closed, irreducible,
reductive matrix group over an algebraically closed field of characteristic `p`. -/
lemma model_of_reductive {p m : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [IsAlgClosed K]
    (H : Subgroup (Matrix (Fin m) (Fin m) K)ˣ)
    (hcl : ∀ g : (Matrix (Fin m) (Fin m) K)ˣ,
      (∀ f ∈ vanIdeal H, eval (matPt g) f = 0) → g ∈ H)
    (hirr : ∀ f g, f * g ∈ vanIdeal H → f ∈ vanIdeal H ∨ g ∈ vanIdeal H)
    (hred : ∀ N : Subgroup H, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥) :
    ∃ (b : (Matrix (Fin m) (Fin m) K)ˣ) (r : ℕ) (w : Fin m → Fin r → ℤ)
      (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))),
      RootS.Data D ∧
      PinBundle.Model (H.map (MulAut.conj b⁻¹).toMonoidHom) w D := by
  obtain ⟨b, w_co, hw_co, hm_co⟩ := NPGroupRoute.MaxWeights.exists_maximal (SatakeData.group H)
  obtain ⟨r, w, D, hD, hM⟩ := TorBasis.ready p hcl hirr hred b hw_co hm_co
  exact ⟨b, r, w, D, hD, hM⟩

/-- Using `conjugateT` and `CocharInTorus.cocharacter_in_T2_of_red`, prove that the split torus
`T₂` lifted from `R₂` into the reductive group `G₂'` is already a maximal torus (i.e. equals its
own centralizer in `G₂'`), and hence `PinBundle.Model G₂' w₂ D₂` holds! -/
theorem model_G2_of_red
    {E Γ₀ k : Type} [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [Infinite k] {p m r₂ : ℕ} [Fact p.Prime] [CharP E p]
    (v : Valuation E Γ₀) (red_OE : v.valuationSubring →+* k)
    (hred_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (hred_surj : Function.Surjective red_OE)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂'_cl : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      (∀ f ∈ vanIdeal G₂', eval (matPt g) f = 0) → g ∈ G₂')
    (hG₂'_irr : ∀ f g, f * g ∈ vanIdeal G₂' → f ∈ vanIdeal G₂' ∨ g ∈ vanIdeal G₂')
    (hG₂'_red : ∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hspan_w₂ : ∀ y : Fin r₂ → ℤ, ∃ c : Fin m → ℤ, ∀ a : Fin r₂, y a = ∑ i : Fin m, c i * w₂ i a)
    (hall_G₂' : ∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈ G₂')
    (hred_mem : ∀ g ∈ G₂', (hle : ∀ i j, v (g.val i j) ≤ 1) → (∀ i j, v (g.inv i j) ≤ 1) →
      (∀ t : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ t).val) →
      ∃ s : Fin r₂ → kˣ, ∀ i j, red_OE ⟨g.val i j, hle i j⟩ = (torUnit w₂ s).val i j) :
    (∀ g ∈ G₂', (∀ t : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ t).val) → ∃ t, g.val = (torUnit w₂ t).val) ∧
    ∃ D₂ : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)),
      RootS.Data D₂ ∧ PinBundle.Model G₂' w₂ D₂ := by
  classical
  -- Step 1: Extract a maximal torus model `(b_max, r_max, w_max, D_max)` of `G₂'`.
  obtain ⟨b_max, r_max, w_max, D_max, -, hM_max⟩ := model_of_reductive G₂' hG₂'_cl hG₂'_irr hG₂'_red
  let G_max := G₂'.map (MulAut.conj b_max⁻¹).toMonoidHom
  obtain ⟨hirr_m, hcl_m, _⟩ := TorBasis.transport hG₂'_cl hG₂'_irr hG₂'_red b_max
  have hg_m := SatakeData.group G_max
  have hi_m := TorBasis.into_irred hirr_m
  have hc_m := TorBasis.into_closed hcl_m
  have htor_m : ∀ s : Fin r_max → Eˣ, torUnit w_max s ∈ G_max := fun s => by
    obtain ⟨g, hg, hge⟩ := hM_max.2.2.2.2.1 s
    have : g = torUnit w_max s := Units.ext hge
    rwa [← this]
  have hmax_m : ∀ g ∈ G_max, (∀ s : Fin r_max → Eˣ, Commute g.val (torUnit w_max s).val) →
      ∃ s : Fin r_max → Eˣ, g.val = (torUnit w_max s).val := hM_max.2.2.2.2.2.1
  have hparam_m : LiuWeyl.WG.torusParam (SatakeData.mats G_max) := by
    rintro t ⟨⟨g, hg, rfl⟩, hdiag⟩
    have hcomm : ∀ s : Fin r_max → Eˣ, Commute g.val (torUnit w_max s).val := fun s => by
      change g.val * Matrix.diagonal _ = Matrix.diagonal _ * g.val
      apply Matrix.ext; intro i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij; exact mul_comm _ _
      · rw [hdiag i j hij, zero_mul, mul_zero]
    obtain ⟨s, hs⟩ := hmax_m g hg hcomm
    refine ⟨r_max, s, fun j i => w_max i j, fun j a => ?_, fun i => ?_⟩
    · refine ⟨torUnit w_max (Pi.mulSingle j a), htor_m _, ?_⟩
      apply Matrix.ext; intro u v
      by_cases huv : u = v
      · subst huv
        simp only [torUnit, diagUnit, LiuWeyl.WY.pt, Matrix.diagonal_apply_eq]
        rw [Finset.prod_eq_single j (fun l _ hne => by simp [Pi.mulSingle_eq_of_ne hne])
          (fun h => (h (Finset.mem_univ j)).elim)]
        simp [Pi.mulSingle_eq_same]
      · simp [torUnit, diagUnit, LiuWeyl.WY.pt, Matrix.diagonal_apply_ne _ huv]
    · have h := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i i) hs
      simpa [torUnit, diagUnit, Matrix.diagonal_apply_eq, show ∀ (S : Finset (Fin r_max)) (f : Fin r_max → Eˣ),
        ((∏ l ∈ S, f l : Eˣ) : E) = ∏ l ∈ S, (f l : E) from fun S f => map_prod (Units.coeHom E) f S] using h
  have hmaxT_m : LiuWeyl.WG.maxT (SatakeData.mats G_max) := by
    rintro _ ⟨g, hg, rfl⟩ hcomm
    have hc : ∀ s : Fin r_max → Eˣ, Commute g.val (torUnit w_max s).val := fun s =>
      hcomm (torUnit w_max s).val ⟨⟨torUnit w_max s, htor_m s, rfl⟩,
        fun i j hij => by simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]⟩
    obtain ⟨s, hs⟩ := hmax_m g hg hc
    exact ⟨⟨g, hg, rfl⟩, fun i j hij => by rw [hs]; simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]⟩
  -- Step 2: Pick a separating vector `v_sep` for `w₂` and conjugate `w_m` into `T_max` via `conjugateT`.
  obtain ⟨v_sep, hv_sep⟩ := exists_sep_vec w₂
  let w_m : Fin m → ℤ := fun i => ∑ a : Fin r₂, w₂ i a * v_sep a
  have hwm_in_G2 : ∀ s : Eˣ, diagUnit (fun i => s ^ w_m i) ∈ G₂' := fun s => by
    have heq : diagUnit (fun i => s ^ w_m i) = torUnit w₂ (fun a => s ^ v_sep a) := by
      apply Units.ext; apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp only [diagUnit, torUnit, Matrix.diagonal_apply_eq]
        change ((s ^ w_m i : Eˣ) : E) = ((∏ a, (s ^ v_sep a) ^ w₂ i a : Eˣ) : E)
        congr 1
        have hps : ∀ (S : Finset (Fin r₂)) (f : Fin r₂ → ℤ), ∏ a ∈ S, s ^ f a = s ^ ∑ a ∈ S, f a :=
          fun S f => by induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
        simp_rw [← zpow_mul]
        rw [hps Finset.univ (fun a => v_sep a * w₂ i a)]
        exact congrArg (s ^ ·) (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      · simp [diagUnit, torUnit, Matrix.diagonal_apply_ne _ hij]
    rw [heq]; exact hall_G₂' _
  have hw_m_ad : ∀ s : Eˣ, LiuWeyl.WC.ad (b_max⁻¹).val (LiuWeyl.WY.pt w_m s) ∈ SatakeData.mats G_max := fun s => by
    refine ⟨b_max⁻¹ * diagUnit (fun i => s ^ w_m i) * b_max, ⟨diagUnit (fun i => s ^ w_m i), hwm_in_G2 s, rfl⟩, ?_⟩
    change (b_max⁻¹).val * (diagUnit (fun i => s ^ w_m i)).val * b_max.val =
      (b_max⁻¹).val * (diagUnit (fun i => s ^ w_m i)).val * (b_max⁻¹).val⁻¹
    rw [show (b_max⁻¹).val⁻¹ = b_max.val from (Matrix.inv_eq_right_inv (b_max⁻¹).val_inv)]
  obtain ⟨z, hz_mem, hz_T⟩ := RPar.conjugateT hg_m hi_m hc_m hparam_m hmaxT_m
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (b_max⁻¹).isUnit) hw_m_ad
  obtain ⟨z_u, hz_u_mem, hz_u_eq⟩ := hz_mem
  let q : (Matrix (Fin m) (Fin m) E)ˣ := z_u * b_max⁻¹
  have hq_conj : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ, g ∈ G₂' ↔ q * g * q⁻¹ ∈ G_max := fun g => by
    constructor
    · intro hg
      have h1 : b_max⁻¹ * g * b_max ∈ G_max := ⟨g, hg, rfl⟩
      have h2 := G_max.mul_mem (G_max.mul_mem hz_u_mem h1) (G_max.inv_mem hz_u_mem)
      simpa [q, mul_assoc] using h2
    · intro hg
      have h1 := G_max.mul_mem (G_max.mul_mem (G_max.inv_mem hz_u_mem) hg) hz_u_mem
      have h2 : b_max⁻¹ * g * b_max ∈ G_max := by simpa [q, mul_assoc] using h1
      obtain ⟨g', hg', heq⟩ := h2
      have : g' = g := by
        have := congrArg (fun x => b_max * x * b_max⁻¹) heq
        simpa [mul_assoc] using this
      rwa [← this]
  -- Step 3: Show `q⁻¹ * T_max * q ≤ T₂` via `cocharacter_in_T2_of_red`.
  have hq_wm_diag : ∀ s : Eˣ, ∀ i j : Fin m,
      (q * diagUnit (fun l => s ^ w_m l) * q⁻¹).val i j ≠ 0 → i = j := fun s => by
    have hT := (hz_T s).2
    have heq : (q * diagUnit (fun l => s ^ w_m l) * q⁻¹).val =
        LiuWeyl.WC.ad (z * (b_max⁻¹).val) (LiuWeyl.WY.pt w_m s) := by
      change (z_u.val * (b_max⁻¹).val) * (diagUnit (fun l => s ^ w_m l)).val * ((b_max⁻¹)⁻¹ * z_u⁻¹).val =
        (z * (b_max⁻¹).val) * (diagUnit (fun l => s ^ w_m l)).val * (z * (b_max⁻¹).val)⁻¹
      rw [hz_u_eq]
      have hqinv : ((b_max⁻¹)⁻¹ * z_u⁻¹).val = (z * (b_max⁻¹).val)⁻¹ := by
        symm; apply Matrix.inv_eq_right_inv
        have := q.val_inv
        change (z_u.val * (b_max⁻¹).val) * ((b_max⁻¹)⁻¹ * z_u⁻¹).val = 1 at this
        rwa [hz_u_eq] at this
      rw [hqinv]
    rw [heq]; intro i j hne; by_contra hij; exact hne (hT i j hij)
  have hTbig_comm_T2 : ∀ (s : Fin r_max → Eˣ) (t : Fin r₂ → Eˣ),
      Commute (q⁻¹ * torUnit w_max s * q).val (torUnit w₂ t).val := fun s t => by
    have hblock : ∀ i j : Fin m, (q⁻¹ * torUnit w_max s * q).val i j ≠ 0 → w₂ i = w₂ j := by
      intro i j hij
      apply (hv_sep i j).mp
      by_contra hne_w
      have hne_s : ∃ c : Eˣ, c ^ (w_m i - w_m j) ≠ 1 := by
        let k_n := (w_m i - w_m j).natAbs
        have hk_pos : 0 < k_n := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_w)
        have hPne : (Polynomial.X ^ k_n - 1 : Polynomial E) ≠ 0 := fun h0 => by
          have := congrArg (fun f : Polynomial E => f.coeff k_n) h0
          simp [Polynomial.coeff_one, hk_pos.ne'] at this
        have hinf : Set.Infinite {x : E | x ≠ 0} := by
          have : {x : E | x ≠ 0} = Set.univ \ {(0 : E)} := by ext x; simp
          rw [this]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
        obtain ⟨x, hx0, hxnot⟩ := hinf.exists_notMem_finset (Polynomial.X ^ k_n - 1 : Polynomial E).roots.toFinset
        refine ⟨Units.mk0 x hx0, fun h1 => ?_⟩
        have h1' := congrArg Units.val h1
        have hxk : x ^ k_n = 1 := by
          rcases Int.natAbs_eq (w_m i - w_m j) with he | he
          · rw [he, zpow_natCast] at h1'; exact h1'
          · rw [he, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_one, inv_eq_one,
              Units.val_pow_eq_pow_val] at h1'; exact h1'
        exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr
          (by simp [Polynomial.IsRoot.def, hxk])))
      obtain ⟨c, hc⟩ := hne_s
      have hcomm_c : (torUnit w_max s).val * (q * diagUnit (fun l => c ^ w_m l) * q⁻¹).val =
          (q * diagUnit (fun l => c ^ w_m l) * q⁻¹).val * (torUnit w_max s).val := by
        apply Matrix.ext; intro u v
        change ((Matrix.diagonal (fun u => ((∏ l, s l ^ w_max u l : Eˣ) : E))) *
          (q * diagUnit (fun l => c ^ w_m l) * q⁻¹).val) u v =
          ((q * diagUnit (fun l => c ^ w_m l) * q⁻¹).val *
          (Matrix.diagonal (fun u => ((∏ l, s l ^ w_max u l : Eˣ) : E)))) u v
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases huv : u = v
        · subst huv; exact mul_comm _ _
        · rw [Classical.byContradiction fun hne => huv (hq_wm_diag c u v hne), mul_zero, zero_mul]
      have hcomm_conj : (q⁻¹ * torUnit w_max s * q).val * (diagUnit (fun l => c ^ w_m l)).val =
          (diagUnit (fun l => c ^ w_m l)).val * (q⁻¹ * torUnit w_max s * q).val := by
        have h := congrArg (fun M => q.inv * M * q.val) hcomm_c
        simpa [Matrix.mul_assoc, q.inv_mul, q.mul_inv] using h
      have hent := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hcomm_conj
      have hent' : ((q⁻¹ * torUnit w_max s * q).val * (Matrix.diagonal fun l => ((c ^ w_m l : Eˣ) : E))) i j =
        ((Matrix.diagonal fun l => ((c ^ w_m l : Eˣ) : E)) * (q⁻¹ * torUnit w_max s * q).val) i j := hent
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent'
      have hval := mul_left_cancel₀ hij (by simpa [mul_comm] using hent')
      apply hc; apply Units.ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_one, zpow_sub₀ c.ne_zero, div_eq_one_iff_eq (zpow_ne_zero _ c.ne_zero)]
      exact hval.symm
    change (q⁻¹ * torUnit w_max s * q).val * Matrix.diagonal _ =
      Matrix.diagonal _ * (q⁻¹ * torUnit w_max s * q).val
    apply Matrix.ext; intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : (q⁻¹ * torUnit w_max s * q).val i j = 0
    · simp [h0]
    · have hweq := hblock i j h0
      have hpeq : (∏ a : Fin r₂, t a ^ w₂ i a) = ∏ a : Fin r₂, t a ^ w₂ j a := by rw [hweq]
      change (q⁻¹ * torUnit w_max s * q).val i j * ((∏ a, t a ^ w₂ j a : Eˣ) : E) =
        ((∏ a, t a ^ w₂ i a : Eˣ) : E) * (q⁻¹ * torUnit w_max s * q).val i j
      rw [hpeq, mul_comm]
  have hcochar_in_T2 : ∀ c : Fin r_max, ∃ u : Fin r₂ → ℤ, ∀ s : Eˣ,
      q⁻¹ * diagUnit (fun i => s ^ w_max i c) * q = torUnit w₂ (fun a => s ^ u a) := fun c => by
    apply cocharacter_in_T2_of_red v red_OE hred_ker hred_surj G₂' w₂ hspan_w₂ hred_mem q⁻¹
      (fun i => w_max i c)
    · intro s
      rw [hq_conj, show q * ((q⁻¹ * diagUnit (fun i => s ^ w_max i c)) * q⁻¹⁻¹) * q⁻¹ =
          diagUnit (fun i => s ^ w_max i c) by group]
      have : diagUnit (fun i => s ^ w_max i c) = torUnit w_max (Pi.mulSingle c s) := by
        apply Units.ext; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij; simp only [diagUnit, torUnit, Matrix.diagonal_apply_eq]
          rw [Finset.prod_eq_single c (fun l _ hne => by simp [Pi.mulSingle_eq_of_ne hne])
            (fun h => (h (Finset.mem_univ c)).elim)]
          simp [Pi.mulSingle_eq_same]
        · simp [diagUnit, torUnit, Matrix.diagonal_apply_ne _ hij]
      rw [this]; exact htor_m _
    · intro s t
      have : diagUnit (fun i => s ^ w_max i c) = torUnit w_max (Pi.mulSingle c s) := by
        apply Units.ext; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij; simp only [diagUnit, torUnit, Matrix.diagonal_apply_eq]
          rw [Finset.prod_eq_single c (fun l _ hne => by simp [Pi.mulSingle_eq_of_ne hne])
            (fun h => (h (Finset.mem_univ c)).elim)]
          simp [Pi.mulSingle_eq_same]
        · simp [diagUnit, torUnit, Matrix.diagonal_apply_ne _ hij]
      rw [this]; exact hTbig_comm_T2 _ t
  choose U_mat hU_mat using hcochar_in_T2
  have hTbig_le_T2 : ∀ s : Fin r_max → Eˣ, ∃ t : Fin r₂ → Eˣ,
      q⁻¹ * torUnit w_max s * q = torUnit w₂ t := fun s => by
    have hlist : ∀ (L : List (Fin r_max)),
        q⁻¹ * diagUnit (fun i => (L.map fun c => s c ^ w_max i c).prod) * q =
          torUnit w₂ (fun a => (L.map fun c => s c ^ U_mat c a).prod) := fun L => by
      induction L with
      | nil =>
        have h1 : diagUnit (fun _ : Fin m => (1 : Eˣ)) = 1 :=
          Units.ext (Matrix.ext fun u v => by by_cases h : u = v <;> simp [diagUnit, h])
        have h2 : torUnit w₂ (fun _ : Fin r₂ => (1 : Eˣ)) = 1 :=
          Units.ext (Matrix.ext fun u v => by by_cases h : u = v <;> simp [torUnit, diagUnit, h])
        simpa [h1, h2] using mul_inv_cancel q⁻¹
      | cons c L ih =>
        have hsplit_d : diagUnit (fun i => ((c :: L).map fun d => s d ^ w_max i d).prod) =
            diagUnit (fun i => s c ^ w_max i c) * diagUnit (fun i => (L.map fun d => s d ^ w_max i d).prod) := by
          apply Units.ext; change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
          rw [Matrix.diagonal_mul_diagonal]; congr 1
        have hsplit_t : torUnit w₂ (fun a => ((c :: L).map fun d => s d ^ U_mat d a).prod) =
            torUnit w₂ (fun a => s c ^ U_mat c a) * torUnit w₂ (fun a => (L.map fun d => s d ^ U_mat d a).prod) := by
          apply Units.ext; change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
          rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l
          change ((∏ a, (s c ^ U_mat c a * (L.map fun d => s d ^ U_mat d a).prod) ^ w₂ l a : Eˣ) : E) =
            ((∏ a, (s c ^ U_mat c a) ^ w₂ l a : Eˣ) : E) *
            ((∏ a, ((L.map fun d => s d ^ U_mat d a).prod) ^ w₂ l a : Eˣ) : E)
          rw [← Units.val_mul, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun a _ => mul_zpow _ _ _
        rw [hsplit_d, hsplit_t, ← hU_mat c, ← ih]; group
    refine ⟨fun a => ((List.finRange r_max).map fun c => s c ^ U_mat c a).prod, ?_⟩
    have htor_eq : torUnit w_max s = diagUnit (fun i => ((List.finRange r_max).map fun c => s c ^ w_max i c).prod) := by
      apply Units.ext; apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
        have hmem : ∀ x : Fin r_max, x ∈ (List.finRange r_max).toFinset := fun x =>
          List.mem_toFinset.mpr (List.mem_finRange x)
        have hf : (List.finRange r_max).toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr hmem
        rw [← hf, List.prod_toFinset _ (List.nodup_finRange r_max)]
      · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
    rw [htor_eq]; exact hlist (List.finRange r_max)
  -- Step 4: Conclude `hG₂'_cent` and `RootS.mkData`!
  have hG₂'_cent : ∀ g ∈ G₂', (∀ t : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ t).val) →
      ∃ t : Fin r₂ → Eˣ, g.val = (torUnit w₂ t).val := fun g hg hcomm => by
    have hq_mem : q * g * q⁻¹ ∈ G_max := (hq_conj g).mp hg
    have hq_comm : ∀ s : Fin r_max → Eˣ, Commute (q * g * q⁻¹).val (torUnit w_max s).val := fun s => by
      obtain ⟨t, ht⟩ := hTbig_le_T2 s
      have ht' : q * torUnit w₂ t * q⁻¹ = torUnit w_max s := by rw [← ht]; group
      rw [← ht']
      have hc' : g * torUnit w₂ t = torUnit w₂ t * g := Units.ext (hcomm t).eq
      have hmul_u : (q * g * q⁻¹) * (q * torUnit w₂ t * q⁻¹) =
          (q * torUnit w₂ t * q⁻¹) * (q * g * q⁻¹) := by
        calc (q * g * q⁻¹) * (q * torUnit w₂ t * q⁻¹)
            = q * (g * torUnit w₂ t) * q⁻¹ := by group
          _ = q * (torUnit w₂ t * g) * q⁻¹ := by rw [hc']
          _ = (q * torUnit w₂ t * q⁻¹) * (q * g * q⁻¹) := by group
      exact congrArg Units.val hmul_u
    obtain ⟨s, hs⟩ := hmax_m _ hq_mem hq_comm
    obtain ⟨t, ht⟩ := hTbig_le_T2 s
    refine ⟨t, ?_⟩
    have hge : g = q⁻¹ * torUnit w_max s * q := by
      have : q * g * q⁻¹ = torUnit w_max s := Units.ext hs
      have := congrArg (fun x => q⁻¹ * x * q) this
      simpa [mul_assoc] using this
    rw [hge, ht]
  exact ⟨hG₂'_cent, RootS.mkData hG₂'_irr hG₂'_cl hG₂'_red hspan_w₂
    (fun s => ⟨torUnit w₂ s, hall_G₂' s, rfl⟩) hG₂'_cent⟩

/-- Differential of `f` at the identity matrix `1` along `A`, written as a vector in `Fin m × Fin m → R`. -/
def d1Vec {R : Type} [CommRing R] {m : ℕ}
    (f : MvPolynomial (Bool × Fin m × Fin m) R) : (Fin m × Fin m) → R :=
  fun p => eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) (pderiv (true, p.1, p.2) f) -
    eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) (pderiv (false, p.1, p.2) f)

lemma d1Vec_add {R : Type} [CommRing R] {m : ℕ}
    (f g : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Vec (f + g) = d1Vec f + d1Vec g := by
  funext ⟨i, j⟩; simp only [d1Vec, map_add, Pi.add_apply]; ring

lemma d1Vec_C_mul {R : Type} [CommRing R] {m : ℕ}
    (c : R) (f : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Vec (C c * f) = c • d1Vec f := by
  funext ⟨i, j⟩
  simp only [d1Vec, Derivation.leibniz, pderiv_C, mul_zero, add_zero, smul_eq_mul,
    map_mul, eval_C, Pi.smul_apply]
  ring

lemma d1Vec_mul_of_eval_one {R : Type} [CommRing R] {m : ℕ}
    (f g : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Vec (f * g) = eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) f • d1Vec g +
      eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) g • d1Vec f := by
  funext ⟨i, j⟩
  simp only [d1Vec, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply]
  ring

lemma d1Vec_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (f : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Vec (MvPolynomial.map φ f) = φ ∘ d1Vec f := by
  have hpt : matPt (1 : (Matrix (Fin m) (Fin m) S)ˣ) =
      φ ∘ matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ) :=
    funext fun ⟨bl, i, j⟩ => by cases bl <;> simp [matPt, Matrix.one_apply, apply_ite φ]
  funext ⟨i, j⟩
  simp only [d1Vec, Function.comp_apply, map_sub, hpt]
  rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map, eval_map, eval_map]
  have hev : ∀ q : MvPolynomial (Bool × Fin m × Fin m) R,
      eval₂ φ (φ ∘ matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) q =
        φ (eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) q) := fun q => by
    have h := MvPolynomial.hom_eval₂ q (RingHom.id R) φ (matPt 1)
    rw [RingHom.comp_id] at h; exact h.symm
  rw [hev, hev]

/-- Elementary splitting of a saturated submodule `K ≤ (ι → OL)` over a DVR `OL`:
for any finite index type `ι`, `K` admits a coordinate complement `S : Finset ι`, so `K` has a
nonzero `E`-annihilator iff `K` has a nonzero `k`-annihilator (for any injective `i_OL_E : OL →+* E`
and residue map `red : OL →+* k` with `ker red = (πL)`). -/
lemma sat_submodule_annih_iff
    {OL E k ι : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Field E] [Field k] [Fintype ι] [DecidableEq ι]
    {πL : OL} (hπL : Irreducible πL)
    (i_OL_E : OL →+* E) (hi_OL_E : Function.Injective i_OL_E)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (K : Submodule OL (ι → OL))
    (hsat : ∀ x : ι → OL, πL • x ∈ K → x ∈ K) :
    (∃ A : ι → E, A ≠ 0 ∧ ∀ f ∈ K, ∑ i, A i * i_OL_E (f i) = 0) ↔
    (∃ B : ι → k, B ≠ 0 ∧ ∀ f ∈ K, ∑ i, B i * red (f i) = 0) := by
  classical
  -- Prove by induction on `n = |s|` that any saturated `K ≤ (ι → OL)` supported on `s : Finset ι`
  -- has a linear functional `φ : (ι → OL) →ₗ[OL] OL` vanishing on `K` with `∃ j ∈ s, φ (e_j) = 1`,
  -- OR `∀ i ∈ s, e_i ∈ K`!
  have hsplit : ∀ (n : ℕ) (s : Finset ι), s.card = n →
      ∀ (M : Submodule OL (ι → OL)),
        (∀ x ∈ M, ∀ i, i ∉ s → x i = 0) →
        (∀ x : ι → OL, (∀ i, i ∉ s → x i = 0) → πL • x ∈ M → x ∈ M) →
        (∀ i ∈ s, Pi.single i 1 ∈ M) ∨
        ∃ φ : (ι → OL) →ₗ[OL] OL, (∀ x ∈ M, φ x = 0) ∧ ∃ j ∈ s, φ (Pi.single j 1) = 1 := by
    intro n; induction n with
    | zero =>
      intro s hs M _ _
      left; intro i hi; rw [Finset.card_eq_zero.mp hs] at hi; exact (Finset.notMem_empty i hi).elim
    | succ n ih =>
      intro s hs M hsupp hmsat
      by_cases hM : M = ⊥
      · right
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        refine ⟨LinearMap.proj j, fun x hx => by rw [hM] at hx; rw [(Submodule.mem_bot OL).mp hx]; rfl, j, hj, by simp⟩
      · obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
        have hex_i : ∃ i, v i ≠ 0 := by
          by_contra h; push Not at h; exact hv0 (funext h)
        obtain ⟨i₀, hi₀⟩ := hex_i
        -- Every nonzero `v i` is `u * πL ^ (a i)`; pick `j ∈ s` minimizing `a`.
        have hfac : ∀ i, v i ≠ 0 → ∃ (a : ℕ) (u : OL), IsUnit u ∧ v i = πL ^ a * u := fun i hi => by
          obtain ⟨a, u, hvu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπL
          exact ⟨a, u.val, u.isUnit, by rw [mul_comm]; exact hvu⟩
        let nz : Finset ι := s.filter fun i => v i ≠ 0
        have hnz_ne : nz.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨by
          by_contra hn; exact hi₀ (hsupp v hvM i₀ hn), hi₀⟩⟩
        let aOf : ι → ℕ := fun i => if h : v i ≠ 0 then (hfac i h).choose else 0
        obtain ⟨j₀, hj₀_nz, hj₀_min⟩ := Finset.exists_min_image nz aOf hnz_ne
        have hj₀_s : j₀ ∈ s := (Finset.mem_filter.mp hj₀_nz).1
        have hj₀_ne : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_nz).2
        let a₀ := aOf j₀
        have hdvd_all : ∀ i, πL ^ a₀ ∣ v i := fun i => by
          by_cases hi : v i = 0
          · rw [hi]; exact dvd_zero _
          · have his : i ∈ nz := Finset.mem_filter.mpr ⟨by
              by_contra hn; exact hi (hsupp v hvM i hn), hi⟩
            have hle : a₀ ≤ aOf i := hj₀_min i his
            obtain ⟨u, hu, heq⟩ := (hfac i hi).choose_spec
            have hve : v i = πL ^ aOf i * u := by simpa [aOf, hi] using heq
            rw [hve]; exact dvd_mul_of_dvd_left (pow_dvd_pow πL hle) u
        choose w hw using hdvd_all
        have hw_supp : ∀ i, i ∉ s → w i = 0 := fun i hi => by
          have := hw i; rw [hsupp v hvM i hi] at this
          exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hπL.ne_zero)
        have hw_mem : w ∈ M := by
          have hpow : ∀ k : ℕ, πL ^ k • w ∈ M → w ∈ M := fun k => by
            induction k with
            | zero => simp
            | succ k ihk =>
              intro hk; apply ihk
              exact hmsat _ (fun i hi => by rw [Pi.smul_apply, hw_supp i hi, smul_zero])
                (by
                  have h1 : πL • (πL ^ k • w) = πL ^ (k + 1) • w := by
                    rw [pow_succ', mul_smul]
                  rwa [h1])
          apply hpow a₀
          have heq : πL ^ a₀ • w = v := funext fun i => (hw i).symm
          rwa [heq]
        have hw_unit : IsUnit (w j₀) := by
          obtain ⟨u, hu, heq⟩ := (hfac j₀ hj₀_ne).choose_spec
          have hve : v j₀ = πL ^ a₀ * u := by
            have h1 : v j₀ = πL ^ (hfac j₀ hj₀_ne).choose * u := heq
            have h2 : a₀ = (hfac j₀ hj₀_ne).choose := dif_pos hj₀_ne
            rwa [h2]
          have hwu : w j₀ = u := mul_left_cancel₀ (pow_ne_zero _ hπL.ne_zero) ((hw j₀).symm.trans hve)
          rwa [hwu]
        let u₀ : OLˣ := hw_unit.unit
        let v' : ι → OL := (u₀⁻¹ : OLˣ).val • w
        have hv'_mem : v' ∈ M := M.smul_mem _ hw_mem
        have hv'_j0 : v' j₀ = 1 := by
          change (u₀⁻¹ : OLˣ).val * w j₀ = 1
          rw [show w j₀ = u₀.val from hw_unit.unit_spec.symm]
          exact u₀.inv_mul
        have hv'_supp : ∀ i, i ∉ s → v' i = 0 := fun i hi => by
          change (u₀⁻¹ : OLˣ).val * w i = 0; rw [hw_supp i hi, mul_zero]
        -- Project `M` onto `s.erase j₀` along `v'`.
        let projM : (ι → OL) →ₗ[OL] (ι → OL) :=
          LinearMap.id - (LinearMap.proj j₀).smulRight v'
        have hproj_j0 : ∀ x, projM x j₀ = 0 := fun x => by
          simp [projM, hv'_j0]
        have hproj_supp : ∀ x, (∀ i, i ∉ s → x i = 0) → ∀ i, i ∉ s.erase j₀ → projM x i = 0 := by
          intro x hx i hi
          by_cases he : i = j₀
          · subst he; exact hproj_j0 x
          · have hns : i ∉ s := fun hs => hi (Finset.mem_erase.mpr ⟨he, hs⟩)
            simp [projM, hx i hns, hv'_supp i hns]
        let M' : Submodule OL (ι → OL) := M.map projM
        have hM'_supp : ∀ x ∈ M', ∀ i, i ∉ s.erase j₀ → x i = 0 := by
          rintro _ ⟨x, hx, rfl⟩ i hi; exact hproj_supp x (hsupp x hx) i hi
        have hM'_le : M' ≤ M := by
          rintro _ ⟨x, hx, rfl⟩; exact M.sub_mem hx (M.smul_mem _ hv'_mem)
        have hM'_sat : ∀ x : ι → OL, (∀ i, i ∉ s.erase j₀ → x i = 0) → πL • x ∈ M' → x ∈ M' := by
          intro x hx hpx
          have hxs : ∀ i, i ∉ s → x i = 0 := fun i hi => hx i (fun h => hi (Finset.mem_of_mem_erase h))
          have hxM : x ∈ M := hmsat x hxs (hM'_le hpx)
          have hxj0 : x j₀ = 0 := hx j₀ (Finset.notMem_erase j₀ s)
          refine ⟨x, hxM, ?_⟩
          funext i; simp [projM, hxj0]
        have hcard : (s.erase j₀).card = n := by rw [Finset.card_erase_of_mem hj₀_s, hs]; rfl
        rcases ih (s.erase j₀) hcard M' hM'_supp hM'_sat with hfull | ⟨φ', hφ'_M', j, hj, hφ'_j⟩
        · left; intro i hi
          by_cases he : i = j₀
          · subst he
            have hdiff : Pi.single i (1 : OL) - v' ∈ M := by
              have : Pi.single i (1 : OL) - v' = -(∑ l ∈ s.erase i, v' l • Pi.single l (1 : OL)) := by
                funext l; simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
                by_cases hlj : l = i
                · subst hlj; simp [hv'_j0]
                · by_cases hls : l ∈ s
                  · simp [hlj, Finset.mem_erase.mpr ⟨hlj, hls⟩]
                  · simp [hlj, Finset.mem_erase, hls, hv'_supp l hls]
              rw [this]
              exact M.neg_mem (Submodule.sum_mem M fun l hl => M.smul_mem _ (hM'_le (hfull l hl)))
            have := M.add_mem hdiff hv'_mem; simpa using this
          · exact hM'_le (hfull i (Finset.mem_erase.mpr ⟨he, hi⟩))
        · right
          refine ⟨φ'.comp projM, fun x hx => hφ'_M' (projM x) ⟨x, hx, rfl⟩, j,
            Finset.mem_of_mem_erase hj, ?_⟩
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [projM, Pi.single_eq_of_ne hne.symm, hφ'_j]
  have hres := hsplit (Fintype.card ι) Finset.univ rfl K (fun _ _ i hi => (hi (Finset.mem_univ i)).elim)
    (fun x _ hx => hsat x hx)
  rcases hres with hfull | ⟨φ, hφ_K, j₀, -, hφ_j0⟩
  · constructor
    · rintro ⟨A, hA, hann⟩; exfalso; apply hA; funext i
      have h0 := hann _ (hfull i (Finset.mem_univ i))
      simp only [Pi.single_apply, apply_ite i_OL_E, map_one, map_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact h0
    · rintro ⟨B, hB, hann⟩; exfalso; apply hB; funext i
      have h0 := hann _ (hfull i (Finset.mem_univ i))
      simp only [Pi.single_apply, apply_ite red, map_one, map_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact h0
  · constructor
    · intro _
      refine ⟨fun i => red (φ (Pi.single i 1)), fun h0 => ?_, fun f hf => ?_⟩
      · have := congrFun h0 j₀; rw [hφ_j0, map_one] at this; exact one_ne_zero this
      · have hsum : f = ∑ i : ι, f i • Pi.single i (1 : OL) := by
          funext l; simp [Finset.sum_apply, Pi.single_apply]
        have h0 := congrArg red (hφ_K f hf)
        rw [hsum, map_sum, map_sum, map_zero] at h0
        simpa [map_smul, smul_eq_mul, map_mul, mul_comm] using h0
    · intro _
      refine ⟨fun i => i_OL_E (φ (Pi.single i 1)), fun h0 => ?_, fun f hf => ?_⟩
      · have := congrFun h0 j₀; rw [hφ_j0, map_one] at this; exact one_ne_zero this
      · have hsum : f = ∑ i : ι, f i • Pi.single i (1 : OL) := by
          funext l; simp [Finset.sum_apply, Pi.single_apply]
        have h0 := congrArg i_OL_E (hφ_K f hf)
        rw [hsum, map_sum, map_sum, map_zero] at h0
        simpa [map_smul, smul_eq_mul, map_mul, mul_comm] using h0

end
end V4UMPA

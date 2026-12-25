import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.NonSplitDec
import Conjectures.CenterManuscripts.PrimeResidueSupply.RayClassPrimes
import Conjectures.CenterManuscripts.PrimeResidueSupply.KummerPrimes

/-!
# CertLift

1. `exists_dirichlet_prime_rat`: Dirichlet primes in arithmetic progressions with Kummer
   power-residue constraints, proved via `PrimeResidueSupply.exists_prime_norm_in_residue_class`
   on `K = ℚ` + `crt_int_list`.
2. `exists_prime_lift_cert` & `exists_cert_of_minor`: Certificate-based lifting for rank ≥ 2
   non-split quadratics using `(I_list, Δ, adj)` integer matrices (avoiding determinant/adjugate
   computability proofs).
-/

namespace PrimeQuadraticDecision

open OAI.NumberTheory.Transcendence.Arith

section DirichletRat

/-- For any `m > 0`, `a : ℤ` with `Int.gcd a m = 1`, and odd prime-power constraints `F`
compatible with `a mod m`, there exists an odd prime `q > N_bound` with `m ∣ (q - a)`
and `∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)`. -/
theorem exists_dirichlet_prime_rat (m : ℕ) (hm : 0 < m) (a : ℤ) (hcop : Int.gcd a m = 1)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2)
    (hF_compat : ∀ pr ∈ F, pr.1 ∣ m → ∃ r : ZMod pr.1, r ^ pr.2 = (a : ZMod pr.1))
    (N_bound : ℕ) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ N_bound < q ∧ (m : ℤ) ∣ ((q : ℤ) - a) ∧
      ∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1) := by
  classical
  -- Collect distinct primes from F that do NOT divide m
  let P_ext : List ℕ := ((F.map Prod.fst).toFinset.filter (fun p => ¬ p ∣ m)).toList
  have hPext_nd : P_ext.Nodup := Finset.nodup_toList _
  have hPext_mem : ∀ p, p ∈ P_ext ↔ (∃ pr ∈ F, pr.1 = p) ∧ ¬ p ∣ m := fun p => by
    simp only [P_ext, Finset.mem_toList, Finset.mem_filter, List.mem_toFinset, List.mem_map]
  have hPext_pr : ∀ p ∈ P_ext, p.Prime := fun p hp => by
    obtain ⟨⟨pr, hpr, rfl⟩, _⟩ := (hPext_mem p).mp hp; exact (hF pr hpr).1
  let mods : List (ℤ × ℕ) := (a, m) :: P_ext.map (fun p => (1, p))
  have hmods_pos : ∀ x ∈ mods, 0 < x.2 := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | htl
    · exact hm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htl; exact (hPext_pr p hp).pos
  have hmods_pw : mods.Pairwise (fun x y => Nat.Coprime x.2 y.2) := by
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro y hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact ((hPext_pr p hp).coprime_iff_not_dvd.mpr ((hPext_mem p).mp hp).2).symm
    · rw [List.pairwise_map]
      have hsub : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) → l.Pairwise Nat.Coprime := by
        intro l hnd hpr; induction l with
        | nil => exact List.Pairwise.nil
        | cons x tl ih =>
          obtain ⟨hx_not, htl_nd⟩ := List.nodup_cons.mp hnd
          refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htl_nd (fun p hp => hpr p (List.mem_cons_of_mem x hp))⟩
          exact (Nat.coprime_primes (hpr x List.mem_cons_self) (hpr y (List.mem_cons_of_mem x hy))).mpr
            (fun h => hx_not (h ▸ hy))
      exact hsub P_ext hPext_nd hPext_pr
  obtain ⟨a_dir, ha_dir⟩ := crt_int_list mods hmods_pos hmods_pw
  let M_dir : ℕ := m * P_ext.prod
  have hPext_prod_pos : 0 < P_ext.prod := List.prod_pos fun p hp => (hPext_pr p hp).pos
  have hMdir_pos : 0 < M_dir := Nat.mul_pos hm hPext_prod_pos
  have hcop_dir : Int.gcd a_dir M_dir = 1 := by
    refine Nat.coprime_of_dvd fun p hp hp_a hp_M => ?_
    have hpa : (p : ℤ) ∣ a_dir := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_a)
    rcases hp.dvd_mul.mp hp_M with hpm | hpP
    · have hda : (p : ℤ) ∣ a := by
        have h1 := dvd_trans (Int.natCast_dvd_natCast.mpr hpm) (ha_dir (a, m) List.mem_cons_self)
        have : a = a_dir - (a_dir - a) := by ring
        rw [this]; exact dvd_sub hpa h1
      have h1 : p ∣ Int.gcd a m := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hda)) hpm
      rw [hcop] at h1; exact hp.not_dvd_one h1
    · have hex_mem : ∀ l : List ℕ, p ∣ l.prod → ∃ p' ∈ l, p ∣ p' := by
        intro l; induction l with
        | nil => intro h; exact absurd h hp.not_dvd_one
        | cons x tl ih =>
          rw [List.prod_cons]; intro h
          rcases hp.dvd_mul.mp h with hx | htl
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨p', hp', hpp'⟩ := ih htl; exact ⟨p', List.mem_cons_of_mem x hp', hpp'⟩
      obtain ⟨p', hp'_mem, hpp'⟩ := hex_mem P_ext hpP
      have heq : p = p' := (Nat.prime_dvd_prime_iff_eq hp (hPext_pr p' hp'_mem)).mp hpp'
      subst heq
      have h1 := ha_dir (1, p) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp'_mem, rfl⟩))
      have hd1 : (p : ℤ) ∣ (1 : ℤ) := by
        have : (1 : ℤ) = a_dir - (a_dir - 1) := by ring
        rw [this]; exact dvd_sub hpa h1
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd1)
  have habv_nat : ∀ (v : FinPlace ℚ) (n : ℕ), v.abv (n : ℚ) ≤ 1 := by
    intro v n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← Place.abv_fin, ← Place.norm_algebraMap, map_add, map_one]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ (by simp))
      rwa [Place.norm_algebraMap, Place.abv_fin]
  have habv_int : ∀ (v : FinPlace ℚ) (z : ℤ), v.abv (z : ℚ) ≤ 1 := by
    intro v z
    rcases Int.natAbs_eq z with h | h
    · have hQ : (z : ℚ) = (z.natAbs : ℚ) := by conv_lhs => rw [h]; rw [Int.cast_natCast]
      rw [hQ]; exact habv_nat v z.natAbs
    · have hQ : (z : ℚ) = -(z.natAbs : ℚ) := by conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast]
      rw [hQ, map_neg_eq_map]; exact habv_nat v z.natAbs
  have habv_add_max : ∀ (v : FinPlace ℚ) (x y : ℚ), v.abv (x + y) ≤ max (v.abv x) (v.abv y) := by
    intro v x y
    rw [← Place.abv_fin, ← Place.norm_algebraMap, map_add]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le_max (le_of_eq (by rw [Place.norm_algebraMap, Place.abv_fin]))
        (le_of_eq (by rw [Place.norm_algebraMap, Place.abv_fin])))
  have ha_cop : ∀ v : FinPlace ℚ, ‖(M_dir : (Place.fin v).Completion)‖ < 1 → v.abv (a_dir : ℚ) = 1 := by
    intro v hv
    have hv_lt : v.abv (M_dir : ℚ) < 1 := by
      have h3 : v.abv (M_dir : ℚ) = ‖(M_dir : (Place.fin v).Completion)‖ := by
        rw [← Place.abv_fin, ← Place.norm_algebraMap, map_natCast]
      linarith
    have hres_pr : v.resPrime.val.Prime := v.resPrime.prop
    have hp_dvd_M : v.resPrime.val ∣ M_dir := by
      by_contra hnd
      have hcop_p : Nat.Coprime v.resPrime.val M_dir := hres_pr.coprime_iff_not_dvd.mpr hnd
      obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hcop_p
      have hv_p : v.abv (v.resPrime.val : ℚ) < 1 := FinPlace.abv_resPrime_lt_one v
      have h1 : (1 : ℝ) = v.abv ((u : ℚ) * (v.resPrime.val : ℚ) + (w : ℚ) * (M_dir : ℚ)) := by
        have hQ : (u : ℚ) * (v.resPrime.val : ℚ) + (w : ℚ) * (M_dir : ℚ) = 1 := by exact_mod_cast huw
        rw [hQ, map_one]
      have htri := habv_add_max v ((u : ℚ) * (v.resPrime.val : ℚ)) ((w : ℚ) * (M_dir : ℚ))
      have hu1 : v.abv ((u : ℚ) * (v.resPrime.val : ℚ)) < 1 := by
        rw [map_mul]
        calc v.abv (u : ℚ) * v.abv (v.resPrime.val : ℚ)
            ≤ 1 * v.abv (v.resPrime.val : ℚ) := mul_le_mul_of_nonneg_right (habv_int v u) (v.abv.nonneg _)
          _ < 1 := by linarith
      have hw1 : v.abv ((w : ℚ) * (M_dir : ℚ)) < 1 := by
        rw [map_mul]
        calc v.abv (w : ℚ) * v.abv (M_dir : ℚ)
            ≤ 1 * v.abv (M_dir : ℚ) := mul_le_mul_of_nonneg_right (habv_int v w) (v.abv.nonneg _)
          _ < 1 := by linarith
      linarith [max_lt hu1 hw1]
    have hp_ndvd_a : ¬ v.resPrime.val ∣ a_dir.natAbs := fun hd =>
      hres_pr.not_dvd_one (hcop_dir ▸ Nat.dvd_gcd hd hp_dvd_M)
    have hcop_pa : Nat.Coprime v.resPrime.val a_dir.natAbs := hres_pr.coprime_iff_not_dvd.mpr hp_ndvd_a
    obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hcop_pa
    have hva_le : v.abv (a_dir : ℚ) ≤ 1 := habv_int v a_dir
    by_contra hne
    have hva_lt : v.abv (a_dir : ℚ) < 1 := lt_of_le_of_ne hva_le hne
    have hva_abs : v.abv (a_dir.natAbs : ℚ) = v.abv (a_dir : ℚ) := by
      rcases Int.natAbs_eq a_dir with h | h
      · have hQ : (a_dir : ℚ) = (a_dir.natAbs : ℚ) := by simpa using congrArg (Int.cast (R := ℚ)) h
        rw [hQ]
      · have hQ : (a_dir : ℚ) = -(a_dir.natAbs : ℚ) := by simpa using congrArg (Int.cast (R := ℚ)) h
        rw [hQ, map_neg_eq_map]
    have h1 : (1 : ℝ) = v.abv ((u : ℚ) * (v.resPrime.val : ℚ) + (w : ℚ) * (a_dir.natAbs : ℚ)) := by
      have hQ : (u : ℚ) * (v.resPrime.val : ℚ) + (w : ℚ) * (a_dir.natAbs : ℚ) = 1 := by
        simpa using congrArg (Int.cast (R := ℚ)) huw
      rw [hQ, map_one]
    have htri := habv_add_max v ((u : ℚ) * (v.resPrime.val : ℚ)) ((w : ℚ) * (a_dir.natAbs : ℚ))
    have hu1 : v.abv ((u : ℚ) * (v.resPrime.val : ℚ)) < 1 := by
      rw [map_mul]
      calc v.abv (u : ℚ) * v.abv (v.resPrime.val : ℚ)
          ≤ 1 * v.abv (v.resPrime.val : ℚ) := mul_le_mul_of_nonneg_right (habv_int v u) (v.abv.nonneg _)
        _ < 1 := by linarith [FinPlace.abv_resPrime_lt_one v]
    have hw1 : v.abv ((w : ℚ) * (a_dir.natAbs : ℚ)) < 1 := by
      rw [map_mul, hva_abs]
      calc v.abv (w : ℚ) * v.abv (a_dir : ℚ)
          ≤ 1 * v.abv (a_dir : ℚ) := mul_le_mul_of_nonneg_right (habv_int v w) (v.abv.nonneg _)
        _ < 1 := by linarith
    linarith [max_lt hu1 hw1]
  have ha_int_Q : IsIntegral ℤ (a_dir : ℚ) := isIntegral_algebraMap (x := a_dir)
  obtain ⟨q, α, hq_pr, hq_gt, _, hα_div, hα_norm⟩ :=
    PrimeResidueSupply.exists_prime_norm_in_residue_class (K := ℚ) M_dir hMdir_pos (a_dir : ℚ)
      ha_int_Q ha_cop (max N_bound 2)
  have hα_eq : α = (q : ℚ) := by simpa [Algebra.norm_self] using hα_norm
  rw [hα_eq] at hα_div
  obtain ⟨k_int, hk_int⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hα_div
  have hMdir_dvd : (M_dir : ℤ) ∣ ((q : ℤ) - a_dir) := by
    refine ⟨k_int, ?_⟩
    apply Int.cast_injective (α := ℚ)
    have hM0 : (M_dir : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMdir_pos.ne'
    have hkQ : (k_int : ℚ) = ((q : ℚ) - (a_dir : ℚ)) / (M_dir : ℚ) := by simpa using hk_int
    push_cast; rw [hkQ]; field_simp [hM0]
  have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  have hq_gt' : N_bound < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hm_dvd : (m : ℤ) ∣ ((q : ℤ) - a) := by
    have h1 : (m : ℤ) ∣ ((q : ℤ) - a_dir) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right m P_ext.prod)) hMdir_dvd
    have h2 : (m : ℤ) ∣ (a_dir - a) := ha_dir (a, m) List.mem_cons_self
    have : (q : ℤ) - a = ((q : ℤ) - a_dir) + (a_dir - a) := by ring
    rw [this]; exact dvd_add h1 h2
  refine ⟨q, hq_pr, hq_odd, hq_gt', hm_dvd, fun pr hpr => ?_⟩
  by_cases hdm : pr.1 ∣ m
  · obtain ⟨r, hr⟩ := hF_compat pr hpr hdm
    refine ⟨r, ?_⟩
    have h1 : (pr.1 : ℤ) ∣ ((q : ℤ) - a) := dvd_trans (Int.natCast_dvd_natCast.mpr hdm) hm_dvd
    have hmod : ((q : ℤ) : ZMod pr.1) = (a : ZMod pr.1) :=
      sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ pr.1).mpr h1)
    rw [hr]; simpa using hmod.symm
  · refine ⟨1, ?_⟩
    have hp_mem : pr.1 ∈ P_ext := (hPext_mem pr.1).mpr ⟨⟨pr, hpr, rfl⟩, hdm⟩
    have h1 : (pr.1 : ℤ) ∣ ((q : ℤ) - a_dir) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right (List.dvd_prod hp_mem) m)) hMdir_dvd
    have h2 : (pr.1 : ℤ) ∣ (a_dir - 1) :=
      ha_dir (1, pr.1) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pr.1, hp_mem, rfl⟩))
    have h3 : (pr.1 : ℤ) ∣ ((q : ℤ) - 1) := by
      have : (q : ℤ) - 1 = ((q : ℤ) - a_dir) + (a_dir - 1) := by ring
      rw [this]; exact dvd_add h1 h2
    have hmod : ((q : ℤ) : ZMod pr.1) = (1 : ZMod pr.1) :=
      sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ pr.1).mpr h3)
    rw [one_pow]; simpa using hmod.symm

end DirichletRat

section CertBridge

/-- Matrix-certificate `kerVec` built from `(I_list, Δ, adj)`. -/
def certIdxOf (I_list : List ℕ) (j : ℕ) : Option ℕ :=
  I_list.findIdx? (fun x => decide (x = j))

def certAdjEntry (adj : List (List ℤ)) (a b : ℕ) : ℤ :=
  ((adj[a]?).getD [])[b]?.getD 0

def certKerVec (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ)) (k j : ℕ) : ℤ :=
  if I_list.contains k then 0
  else if j = k then Δ
  else match certIdxOf I_list j with
    | none => 0
    | some a =>
      -((List.range I_list.length).map (fun b =>
        certAdjEntry adj a b * quadMatNat p (I_list[b]?.getD 0) k)).sum

def certCenterVec (p : QuadInput) (I_list : List ℕ) (adj : List (List ℤ)) (j : ℕ) : ℤ :=
  match certIdxOf I_list j with
  | none => 0
  | some a =>
    -((List.range I_list.length).map (fun b =>
      certAdjEntry adj a b * quadLinNat p (I_list[b]?.getD 0))).sum

def certN (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ)) : ℤ :=
  (((List.range p.1).map (fun i =>
    ((List.range p.1).map (fun j =>
      quadMatNat p i j * certCenterVec p I_list adj i * certCenterVec p I_list adj j)).sum)).sum) -
  2 * Δ ^ 2 * quadConstNat p

lemma list_range_map_sum_eq_fin_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

lemma quadMatNat_eq_quadMat' (p : QuadInput) (i j : Fin p.1) :
    quadMatNat p i.1 j.1 = quadMat p i j := quadMatNat_eq p i j

lemma quadLinNat_eq_quadLin' (p : QuadInput) (i : Fin p.1) :
    quadLinNat p i.1 = quadLin p i := quadLinNat_eq p i

lemma quadConstNat_eq_quadConst' (p : QuadInput) :
    quadConstNat p = quadConst p := quadConstNat_eq p

/-- Convert a strictly sorted list `I_list` of indices `< p.1` to a `Finset (Fin p.1)`. -/
def listToFinsetFin (n : ℕ) (I_list : List ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => I_list.contains i.1)

lemma certIdxOf_some_iff {I_list : List ℕ} (hnd : I_list.Nodup) (j a : ℕ) :
    certIdxOf I_list j = some a ↔ ∃ h : a < I_list.length, I_list[a] = j := by
  unfold certIdxOf
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨h, heq, _⟩; exact ⟨h, of_decide_eq_true heq⟩
  · rintro ⟨h, heq⟩
    refine ⟨h, decide_eq_true heq, fun c hc => ?_⟩
    simp only [decide_eq_true_eq]
    intro hce
    have hlt : c < I_list.length := lt_trans hc h
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have := congrArg Fin.val (hinj (a₁ := ⟨c, hlt⟩) (a₂ := ⟨a, h⟩) (hce.trans heq.symm))
    dsimp at this; omega

lemma certIdxOf_none_iff (I_list : List ℕ) (j : ℕ) :
    certIdxOf I_list j = none ↔ j ∉ I_list := by
  unfold certIdxOf
  rw [List.findIdx?_eq_none_iff]
  constructor
  · intro h hj; exact absurd rfl (of_decide_eq_false (h j hj))
  · intro h x hx; rw [decide_eq_false_iff_not]; intro hxj; exact h (hxj ▸ hx)

/-- Core algebraic bridge: a valid `(I_list, Δ, adj)` certificate implies `minorDet ≠ 0`,
`hker`, `hin`, and relates `(Δ_true, u₀_true, N_true)` to `(Δ, certCenterVec, certN)`. -/
lemma cert_valid_bridge (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
    (hnd : I_list.Nodup) (hlt : ∀ x ∈ I_list, x < p.1) (hΔ : Δ ≠ 0)
    (hinv : ∀ a < I_list.length, ∀ b < I_list.length,
      ((List.range I_list.length).map (fun c =>
        quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
      if a = b then Δ else 0)
    (hker_c : ∀ k < p.1, ∀ i < p.1,
      ((List.range p.1).map (fun j => quadMatNat p i j * certKerVec p I_list Δ adj k j)).sum = 0)
    (hin_c : ∀ k < p.1,
      ((List.range p.1).map (fun j => quadLinNat p j * certKerVec p I_list Δ adj k j)).sum = 0) :
    let I := listToFinsetFin p.1 I_list
    let Δ_t := minorDet (quadMat p) I
    let u₀_t := centerVec (quadMat p) (quadLin p) I
    let N_t := matQ (quadMat p) u₀_t - 2 * Δ_t ^ 2 * quadConst p
    I.card = I_list.length ∧
    Δ_t ≠ 0 ∧
    Δ_t ∣ Δ ^ I_list.length ∧
    (∀ k i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0) ∧
    (∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0) ∧
    Δ_t ^ 2 * certN p I_list Δ adj = Δ ^ 2 * N_t := by
  classical
  intro I Δ_t u₀_t N_t
  have hmem_I : ∀ i : Fin p.1, i ∈ I ↔ i.1 ∈ I_list := fun i => by
    simp [I, listToFinsetFin, List.contains_iff_mem]
  -- Equivalence e : Fin I_list.length ≃ I
  let e : Fin I_list.length ≃ I :=
    { toFun := fun a => ⟨⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩, (hmem_I _).mpr (List.getElem_mem a.2)⟩
      invFun := fun i =>
        let h := List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2)
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun a => by
        apply Fin.ext
        have h := List.mem_iff_getElem.mp (List.getElem_mem a.2)
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have heq_f : (⟨h.choose, h.choose_spec.1⟩ : Fin I_list.length) = a :=
          hinj (a₁ := ⟨h.choose, h.choose_spec.1⟩) (a₂ := a) h.choose_spec.2
        exact congrArg Fin.val heq_f
      right_inv := fun i => by
        apply Subtype.ext; apply Fin.ext
        have h := List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2)
        exact h.choose_spec.2 }
  have hcard : I.card = I_list.length := by
    rw [← Fintype.card_coe, ← Fintype.card_fin I_list.length]
    exact Fintype.card_congr e.symm
  -- Matrix equality M_I' * A_c = Δ • 1 on Fin I_list.length
  let M_I' : Matrix (Fin I_list.length) (Fin I_list.length) ℤ :=
    Matrix.of fun a b => quadMat p (e a).1 (e b).1
  let A_c : Matrix (Fin I_list.length) (Fin I_list.length) ℤ :=
    Matrix.of fun a b => certAdjEntry adj a.1 b.1
  have hmul : M_I' * A_c = Δ • (1 : Matrix (Fin I_list.length) (Fin I_list.length) ℤ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, M_I', A_c, Matrix.of_apply]
    have h1 := hinv a.1 a.2 b.1 b.2
    have hsum : ∑ c : Fin I_list.length, quadMat p (e a).1 (e c).1 * certAdjEntry adj c.1 b.1 =
        ((List.range I_list.length).map (fun c =>
          quadMatNat p (I_list[a.1]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b.1)).sum := by
      rw [list_range_map_sum_eq_fin_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem c.2, Option.getD_some]
      rw [← quadMatNat_eq_quadMat' p (e a).1 (e c).1]
      rfl
    rw [hsum, h1]
    by_cases hab : a = b
    · subst hab; simp
    · have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      simp [hab, this]
  have hdet_eq : M_I'.det = Δ_t := by
    have hre : M_I' = (minorMat (quadMat p) I).reindex e.symm e.symm := by
      ext a b; simp [M_I', minorMat]
    rw [hre, Matrix.det_reindex_self]; rfl
  have hdet_mul : Δ_t * A_c.det = Δ ^ I_list.length := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
    exact h
  have hΔt_ne : Δ_t ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet_mul
    exact pow_ne_zero I_list.length hΔ hdet_mul.symm
  have hΔt_dvd : Δ_t ∣ Δ ^ I_list.length := ⟨A_c.det, hdet_mul.symm⟩
  -- Helper: converting range sum to Fin sum
  have hsum_fin : ∀ f : ℕ → ℤ, ((List.range p.1).map f).sum = ∑ j : Fin p.1, f j.1 :=
    list_range_map_sum_eq_fin_sum p.1
  -- Helper: Δ_t • certKerVec k = Δ • kerVec M I k!
  have hker_rel : ∀ k j : Fin p.1, Δ_t * certKerVec p I_list Δ adj k.1 j.1 = Δ * kerVec (quadMat p) I k j := by
    intro k
    by_cases hk : k ∈ I
    · intro j
      have hk_in : k.1 ∈ I_list := (hmem_I k).mp hk
      simp [certKerVec, hk_in, kerVec, hk]
    · have hk_not : k.1 ∉ I_list := fun h => hk ((hmem_I k).mpr h)
      have hout : ∀ j : Fin p.1, j ∉ I → Δ_t * certKerVec p I_list Δ adj k.1 j.1 = Δ * kerVec (quadMat p) I k j := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [certKerVec, hk_not, kerVec, hk]; ring
        · have hjk' : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          have hj_none : certIdxOf I_list j.1 = none := (certIdxOf_none_iff I_list j.1).mpr (fun h => hj ((hmem_I j).mpr h))
          simp [certKerVec, hk_not, hjk', hj_none, kerVec, hk, hjk, hj]
      -- On I, M_I * (certKerVec k)_I = -Δ * (M_*,k)_I and M_I * (kerVec k)_I = -Δ_t * (M_*,k)_I!
      have hdiff_ker : (minorMat (quadMat p) I).mulVec
          (fun j : I => Δ_t * certKerVec p I_list Δ adj k.1 j.1 - Δ * kerVec (quadMat p) I k j.1) = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, minorMat, Matrix.of_apply]
        -- 1. ∑ j : I, M i j * certKerVec k j = -Δ * M i k (from hker_c k i and hout)
        have hc1 : ∑ j : I, quadMat p i.1 j.1 * certKerVec p I_list Δ adj k.1 j.1 = -(Δ * quadMat p i.1 k) := by
          have h0 := hker_c k.1 k.2 i.1.1 i.1.2
          rw [hsum_fin] at h0
          have hfull : ∑ j : Fin p.1, quadMat p i.1 j * certKerVec p I_list Δ adj k.1 j.1 = 0 := by
            refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
            rw [← quadMatNat_eq_quadMat' p i.1 j]
          have hsplit : ∑ j : Fin p.1, quadMat p i.1 j * certKerVec p I_list Δ adj k.1 j.1 =
              (∑ j ∈ I, quadMat p i.1 j * certKerVec p I_list Δ adj k.1 j.1) +
              quadMat p i.1 k * Δ := by
            have hsub : ∑ j : Fin p.1, quadMat p i.1 j * certKerVec p I_list Δ adj k.1 j.1 =
                ∑ j ∈ insert k I, quadMat p i.1 j * certKerVec p I_list Δ adj k.1 j.1 := by
              symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj
              have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self k I)
              have hjI : j ∉ I := fun h => hj (Finset.mem_insert_of_mem h)
              have hj_none : certIdxOf I_list j.1 = none := (certIdxOf_none_iff I_list j.1).mpr (fun h => hjI ((hmem_I j).mpr h))
              have hjk' : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
              simp [certKerVec, hk_not, hjk', hj_none]
            rw [hsub, Finset.sum_insert hk]
            have hkk : certKerVec p I_list Δ adj k.1 k.1 = Δ := by simp [certKerVec, hk_not]
            rw [hkk]; ring
          rw [hsplit, ← Finset.sum_coe_sort I] at hfull; linarith
        -- 2. ∑ j : I, M i j * kerVec k j = -Δ_t * M i k (by Matrix.mul_adjugate)
        have hc2 : ∑ j : I, quadMat p i.1 j.1 * kerVec (quadMat p) I k j.1 = -(Δ_t * quadMat p i.1 k) := by
          have hker_I : ∀ j : I, kerVec (quadMat p) I k j.1 =
              -(∑ r : I, (minorMat (quadMat p) I).adjugate j r * quadMat p r.1 k) := fun j => by
            have hjk : j.1 ≠ k := fun h => hk (h ▸ j.2)
            simp [kerVec, hk, hjk, j.2]
          simp_rw [hker_I, mul_neg, Finset.sum_neg_distrib]
          congr 1
          calc ∑ j : I, quadMat p i.1 j.1 * ∑ r : I, (minorMat (quadMat p) I).adjugate j r * quadMat p r.1 k
              = ∑ r : I, (∑ j : I, (minorMat (quadMat p) I) i j * (minorMat (quadMat p) I).adjugate j r) * quadMat p r.1 k := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by dsimp [minorMat]; ring
            _ = ∑ r : I, ((minorMat (quadMat p) I * (minorMat (quadMat p) I).adjugate) i r) * quadMat p r.1 k := rfl
            _ = ∑ r : I, (if i = r then Δ_t else 0) * quadMat p r.1 k := by
                refine Finset.sum_congr rfl fun r _ => ?_
                have hma := congrArg (fun M => M i r) (Matrix.mul_adjugate (minorMat (quadMat p) I))
                rw [hma, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
                by_cases hir : i = r
                · subst hir; rw [if_pos rfl, if_pos rfl, mul_one]; rfl
                · rw [if_neg hir, if_neg hir, mul_zero]
            _ = Δ_t * quadMat p i.1 k := by simp
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ j : I, quadMat p i.1 j.1 * (Δ_t * certKerVec p I_list Δ adj k.1 j.1) =
            Δ_t * ∑ j : I, quadMat p i.1 j.1 * certKerVec p I_list Δ adj k.1 j.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j : I, quadMat p i.1 j.1 * (Δ * kerVec (quadMat p) I k j.1) =
            Δ * ∑ j : I, quadMat p i.1 j.1 * kerVec (quadMat p) I k j.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2, hc1, hc2]; ring
      -- Multiply by adjugate(minorMat) to get Δ_t * (diff) = 0, hence diff = 0!
      have hdiff0 : ∀ j : I, Δ_t * certKerVec p I_list Δ adj k.1 j.1 = Δ * kerVec (quadMat p) I k j.1 := by
        intro j
        have h := congrFun (congrArg ((minorMat (quadMat p) I).adjugate.mulVec) hdiff_ker) j
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h
        have h0 := (mul_eq_zero.mp h).resolve_left hΔt_ne
        linarith
      intro j
      by_cases hj : j ∈ I
      · exact hdiff0 ⟨j, hj⟩
      · exact hout j hj
  -- Now hker and hin follow immediately from hker_c and hin_c!
  have hker : ∀ k i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0 := by
    intro k i
    have hmul0 : Δ * ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ j : Fin p.1, Δ * (quadMat p i j * kerVec (quadMat p) I k j) =
          Δ_t * ∑ j : Fin p.1, quadMat p i j * certKerVec p I_list Δ adj k.1 j.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have := hker_rel k j; linear_combination quadMat p i j * this.symm
      rw [h1]
      have h0 := hker_c k.1 k.2 i.1 i.2
      rw [hsum_fin] at h0
      have h2 : ∑ j : Fin p.1, quadMat p i j * certKerVec p I_list Δ adj k.1 j.1 = 0 := by
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
        rw [quadMatNat_eq_quadMat' p i j]
      rw [h2, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hΔ
  have hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0 := by
    intro k
    have hmul0 : Δ * ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ j : Fin p.1, Δ * (quadLin p j * kerVec (quadMat p) I k j) =
          Δ_t * ∑ j : Fin p.1, quadLin p j * certKerVec p I_list Δ adj k.1 j.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have := hker_rel k j; linear_combination quadLin p j * this.symm
      rw [h1]
      have h0 := hin_c k.1 k.2
      rw [hsum_fin] at h0
      have h2 : ∑ j : Fin p.1, quadLin p j * certKerVec p I_list Δ adj k.1 j.1 = 0 := by
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
        rw [quadLinNat_eq_quadLin' p j]
      rw [h2, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hΔ
  -- Center vector relation: Δ_t * certCenterVec j = Δ * u₀_t j!
  have hcenter_rel : ∀ j : Fin p.1, Δ_t * certCenterVec p I_list adj j.1 = Δ * u₀_t j := by
    have hdiff_c : (minorMat (quadMat p) I).mulVec
        (fun j : I => Δ_t * certCenterVec p I_list adj j.1 - Δ * u₀_t j.1) = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, minorMat, Matrix.of_apply]
      have hc1 : ∑ j : I, quadMat p i.1 j.1 * certCenterVec p I_list adj j.1 = -(Δ * quadLin p i.1) := by
        -- Use e : Fin I_list.length ≃ I and hinv!
        rw [← Equiv.sum_comp e]
        have hcv : ∀ a : Fin I_list.length, certCenterVec p I_list adj (e a).1.1 =
            -(∑ b : Fin I_list.length, certAdjEntry adj a.1 b.1 * quadLin p (e b).1) := fun a => by
          unfold certCenterVec
          have hidx : certIdxOf I_list (e a).1.1 = some a.1 := (certIdxOf_some_iff hnd _ _).mpr ⟨a.2, rfl⟩
          rw [hidx]; dsimp only; rw [list_range_map_sum_eq_fin_sum]
          congr 1; refine Finset.sum_congr rfl fun b _ => ?_
          simp only [List.getElem?_eq_getElem b.2, Option.getD_some]
          rw [← quadLinNat_eq_quadLin' p (e b).1]; rfl
        simp_rw [hcv, mul_neg, Finset.sum_neg_distrib]
        congr 1
        let a0 : Fin I_list.length := e.symm i
        have ha0 : e a0 = i := e.apply_symm_apply i
        calc ∑ a : Fin I_list.length, quadMat p i.1 (e a).1 * ∑ b : Fin I_list.length, certAdjEntry adj a.1 b.1 * quadLin p (e b).1
            = ∑ b : Fin I_list.length, (∑ a : Fin I_list.length, M_I' a0 a * A_c a b) * quadLin p (e b).1 := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, M_I', A_c, Matrix.of_apply, ha0]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ b : Fin I_list.length, ((M_I' * A_c) a0 b) * quadLin p (e b).1 := rfl
          _ = ∑ b : Fin I_list.length, (if a0 = b then Δ else 0) * quadLin p (e b).1 := by
              rw [hmul]; refine Finset.sum_congr rfl fun b _ => ?_
              simp [Matrix.smul_apply, Matrix.one_apply]
          _ = Δ * quadLin p i.1 := by simp [ha0]
      have hc2 : ∑ j : I, quadMat p i.1 j.1 * u₀_t j.1 = -(Δ_t * quadLin p i.1) := by
        have hfull := mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin i.1
        have hsub : ∑ j : Fin p.1, quadMat p i.1 j * u₀_t j = ∑ j ∈ I, quadMat p i.1 j * u₀_t j := by
          symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; simp [u₀_t, centerVec, hj]
        rw [hsub, ← Finset.sum_coe_sort I] at hfull; exact hfull
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j : I, quadMat p i.1 j.1 * (Δ_t * certCenterVec p I_list adj j.1) =
          Δ_t * ∑ j : I, quadMat p i.1 j.1 * certCenterVec p I_list adj j.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : I, quadMat p i.1 j.1 * (Δ * u₀_t j.1) =
          Δ * ∑ j : I, quadMat p i.1 j.1 * u₀_t j.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, hc1, hc2]; ring
    intro j
    by_cases hj : j ∈ I
    · have h := congrFun (congrArg ((minorMat (quadMat p) I).adjugate.mulVec) hdiff_c) ⟨j, hj⟩
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h
      have h0 := (mul_eq_zero.mp h).resolve_left hΔt_ne
      linarith
    · have hj_none : certIdxOf I_list j.1 = none := (certIdxOf_none_iff I_list j.1).mpr (fun h => hj ((hmem_I j).mpr h))
      simp [certCenterVec, hj_none, u₀_t, centerVec, hj]
  -- Finally, Δ_t^2 * certN = Δ^2 * N_t!
  have hN_rel : Δ_t ^ 2 * certN p I_list Δ adj = Δ ^ 2 * N_t := by
    unfold certN
    rw [hsum_fin]
    have hmat : ∑ i : Fin p.1, ((List.range p.1).map (fun j =>
          quadMatNat p i.1 j * certCenterVec p I_list adj i.1 * certCenterVec p I_list adj j)).sum =
        ∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * certCenterVec p I_list adj i.1 * certCenterVec p I_list adj j.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum_fin]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← quadMatNat_eq_quadMat' p i j]
    rw [hmat, quadConstNat_eq_quadConst' p]
    dsimp [N_t, matQ, matB]
    have hmul_sum : Δ_t ^ 2 * ∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * certCenterVec p I_list adj i.1 * certCenterVec p I_list adj j.1 =
        Δ ^ 2 * ∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * u₀_t i * u₀_t j := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := hcenter_rel i; have hj := hcenter_rel j
      calc Δ_t ^ 2 * (quadMat p i j * certCenterVec p I_list adj i.1 * certCenterVec p I_list adj j.1)
          = quadMat p i j * (Δ_t * certCenterVec p I_list adj i.1) * (Δ_t * certCenterVec p I_list adj j.1) := by ring
        _ = quadMat p i j * (Δ * u₀_t i) * (Δ * u₀_t j) := by rw [hi, hj]
        _ = Δ ^ 2 * (quadMat p i j * u₀_t i * u₀_t j) := by ring
    linear_combination hmul_sum
  exact ⟨hcard, hΔt_ne, hΔt_dvd, hker, hin, hN_rel⟩

/-- Certificate-based lifting theorem combining `exists_prime_lift_rank2` and `exists_prime_lift_rank3`! -/
theorem exists_prime_lift_cert (p : QuadInput) (hnot_split : ¬ quadSplit p)
    (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
    (hnd : I_list.Nodup) (hlt : ∀ x ∈ I_list, x < p.1) (hlen : 2 ≤ I_list.length) (hΔ : Δ ≠ 0)
    (hinv : ∀ a < I_list.length, ∀ b < I_list.length,
      ((List.range I_list.length).map (fun c =>
        quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
      if a = b then Δ else 0)
    (hker_c : ∀ k < p.1, ∀ i < p.1,
      ((List.range p.1).map (fun j => quadMatNat p i j * certKerVec p I_list Δ adj k j)).sum = 0)
    (hin_c : ∀ k < p.1,
      ((List.range p.1).map (fun j => quadLinNat p j * certKerVec p I_list Δ adj k j)).sum = 0)
    (SList : List ℕ) (hSList : ∀ q ∈ SList, q.Prime ∧ Odd q)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList)
    (hcase :
      (certN p I_list Δ adj ≠ 0 ∧
        (∃ x : Fin p.1 → ℚ, quadEval p 1 x = 0) ∧
        ∀ q : ℕ, q.Prime → q ∉ SList → q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs) →
          ∃ z : Fin p.1 → ℤ,
            ((q : ℤ) ^ (2 * (2 * I_list.length * multiplicity q Δ.natAbs +
              multiplicity q (certN p I_list Δ adj).natAbs) + 1)) ∣ quadEvalInt p z) ∨
      (3 ≤ I_list.length ∧ certN p I_list Δ adj = 0 ∧
        ∃ (z_iso : Fin p.1 → ℤ) (j_iso : Fin p.1),
          matQ (quadMat p) z_iso = 0 ∧
          (∑ r : Fin p.1, quadMat p j_iso r * z_iso r ≠ 0) ∧
          ∀ q : ℕ, q.Prime → q ∉ SList →
            q ∣ (2 * Δ.natAbs * (∑ r : Fin p.1, quadMat p j_iso r * z_iso r).natAbs) →
            ∃ z : Fin p.1 → ℤ,
              ((q : ℤ) ^ (4 * multiplicity q (∑ r : Fin p.1, quadMat p j_iso r * z_iso r).natAbs + 1)) ∣ quadEvalInt p z))
    (N_bound : ℕ) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ N_bound < q ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
      quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))) p := by
  let I := listToFinsetFin p.1 I_list
  let Δ_t := minorDet (quadMat p) I
  let u₀_t := centerVec (quadMat p) (quadLin p) I
  let N_t := matQ (quadMat p) u₀_t - 2 * Δ_t ^ 2 * quadConst p
  obtain ⟨hcard, hΔt_ne, hΔt_dvd, hker, hin, hN_rel⟩ :=
    cert_valid_bridge p I_list Δ adj hnd hlt hΔ hinv hker_c hin_c
  rcases hcase with ⟨hNc_ne, hxQ, hloc_A⟩ | ⟨h3, hNc0, z_iso, j_iso, hz_iso, hg_iso, hloc_B⟩
  · -- Case A: N_cand ≠ 0
    have hNt_ne : N_t ≠ 0 := fun h0 => by
      change Δ_t ^ 2 * certN p I_list Δ adj = Δ ^ 2 * N_t at hN_rel
      rw [h0, mul_zero] at hN_rel
      exact mul_ne_zero (pow_ne_zero 2 hΔt_ne) hNc_ne hN_rel
    -- Helper: q ∣ 2 * Δ_t * N_t → q ∣ 2 * Δ * N_cand AND multiplicity q N_t ≤ 2 * r * multiplicity q Δ + multiplicity q N_cand!
    have hq_rel : ∀ q : ℕ, q.Prime →
        (q ∣ (2 * Δ_t.natAbs * N_t.natAbs) → q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs)) ∧
        multiplicity q N_t.natAbs ≤ 2 * I_list.length * multiplicity q Δ.natAbs + multiplicity q (certN p I_list Δ adj).natAbs := by
      intro q hq
      have : Fact q.Prime := ⟨hq⟩
      have hΔt_dvd_nat : Δ_t.natAbs ∣ Δ.natAbs ^ I_list.length := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_pow]
        have := Int.dvd_natAbs.mpr hΔt_dvd
        simpa [Int.natAbs_pow] using this
      have hNt_dvd_nat : N_t.natAbs ∣ Δ_t.natAbs ^ 2 * (certN p I_list Δ adj).natAbs := by
        have h1 : N_t ∣ Δ ^ 2 * N_t := dvd_mul_left _ _
        rw [← hN_rel] at h1
        have h2 := Int.dvd_natAbs.mpr h1
        rw [Int.natAbs_mul, Int.natAbs_pow] at h2
        exact Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using h2)
      constructor
      · intro hq_d
        rcases hq.dvd_mul.mp hq_d with h2Δ | hNt
        · rcases hq.dvd_mul.mp h2Δ with h2 | hΔt
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow (dvd_trans hΔt hΔt_dvd_nat)) 2) _
        · rcases hq.dvd_mul.mp (dvd_trans hNt hNt_dvd_nat) with hΔt2 | hNc
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow (dvd_trans (hq.dvd_of_dvd_pow hΔt2) hΔt_dvd_nat)) 2) _
          · exact dvd_mul_of_dvd_right hNc _
      have h1 : ∀ n : ℕ, ∀ m : ℕ, m ≠ 0 → multiplicity q (m ^ n) = n * multiplicity q m := by
        intro n m hm; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Nat.multiplicity_mul (pow_ne_zero n hm) hm, ih]; ring
      · have hle1 : multiplicity q N_t.natAbs ≤ multiplicity q (Δ_t.natAbs ^ 2 * (certN p I_list Δ adj).natAbs) := by
          apply (multiplicity_dvd_iff_le (by positivity : Δ_t.natAbs ^ 2 * (certN p I_list Δ adj).natAbs ≠ 0)).mp
          exact dvd_trans (pow_multiplicity_dvd q N_t.natAbs) hNt_dvd_nat
        have hle2 : multiplicity q Δ_t.natAbs ≤ I_list.length * multiplicity q Δ.natAbs := by
          have h2 : multiplicity q Δ_t.natAbs ≤ multiplicity q (Δ.natAbs ^ I_list.length) := by
            apply (multiplicity_dvd_iff_le (pow_ne_zero _ (Int.natAbs_pos.mpr hΔ).ne')).mp
            exact dvd_trans (pow_multiplicity_dvd q Δ_t.natAbs) hΔt_dvd_nat
          rwa [h1 I_list.length Δ.natAbs (Int.natAbs_pos.mpr hΔ).ne'] at h2
        rw [Nat.multiplicity_mul (pow_ne_zero 2 (Int.natAbs_pos.mpr hΔt_ne).ne') (Int.natAbs_pos.mpr hNc_ne).ne',
          h1 2 Δ_t.natAbs (Int.natAbs_pos.mpr hΔt_ne).ne'] at hle1
        have hmul_assoc : 2 * (I_list.length * multiplicity q Δ.natAbs) = 2 * I_list.length * multiplicity q Δ.natAbs := by ring
        omega
    by_cases h2 : I.card = 2
    · refine exists_prime_lift_rank2 p I h2 hΔt_ne hker hin hnot_split hNt_ne hxQ SList hSList F hF ?_ N_bound
      intro q hq hqS hq_d
      obtain ⟨z, hz⟩ := hloc_A q hq hqS ((hq_rel q hq).1 hq_d)
      exact ⟨z, dvd_trans (pow_dvd_pow (q : ℤ) (by
        have hrel := (hq_rel q hq).2
        have : 2 * multiplicity q N_t.natAbs + 1 ≤ 2 * (2 * I_list.length * multiplicity q Δ.natAbs + multiplicity q (certN p I_list Δ adj).natAbs) + 1 := by omega
        exact this)) hz⟩
    · have h3 : 3 ≤ I.card := by change I.card = I_list.length at hcard; omega
      obtain ⟨x_Q, hx_Q⟩ := hxQ
      have hsmooth := smooth_rat_of_N_ne_zero p I hker hin hNt_ne x_Q hx_Q
      refine exists_prime_lift_rank3 p I h3 hΔt_ne hker hin x_Q hx_Q hsmooth SList hSList F hF ?_ N_bound
      intro q hq hqS
      by_cases hq_d : q ∣ (2 * Δ_t.natAbs * N_t.natAbs)
      · obtain ⟨z, hz⟩ := hloc_A q hq hqS ((hq_rel q hq).1 hq_d)
        have hz' : ((q : ℤ) ^ (2 * multiplicity q N_t.natAbs + 1)) ∣ quadEvalInt p z :=
          dvd_trans (pow_dvd_pow (q : ℤ) (by have := (hq_rel q hq).2; omega)) hz
        obtain ⟨j, hj⟩ := smooth_of_N_ne_zero p I hker hin hNt_ne q hq z hz'
        exact ⟨multiplicity q N_t.natAbs, z, j, hz', hj⟩
      · have hq_odd : Odd q := hq.odd_of_ne_two fun h2' => by
          subst h2'; exact hq_d (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
        have hΔq : ¬ (q : ℤ) ∣ Δ_t := fun hd => hq_d (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) 2) _)
        have hNq : ¬ (q : ℤ) ∣ N_t := fun hd => hq_d (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) _)
        obtain ⟨z, hz⟩ := unramified_local_sol hq hq_odd p I (by omega) hker hin hΔq hNq 1
        have : Fact q.Prime := ⟨hq⟩
        have hv0 : multiplicity q N_t.natAbs = 0 :=
          padicValNat.eq_zero_of_not_dvd fun hd => hNq (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
        have hz' : ((q : ℤ) ^ (2 * multiplicity q N_t.natAbs + 1)) ∣ quadEvalInt p z := by simpa [hv0] using hz
        obtain ⟨j, hj⟩ := smooth_of_N_ne_zero p I hker hin hNt_ne q hq z hz'
        have hj' : ¬ ((q : ℤ) ^ (multiplicity q N_t.natAbs + 1)) ∣ (∑ r : Fin p.1, quadMat p j r * z r + quadLin p j) := hj
        rw [hv0] at hj'
        exact ⟨0, z, j, by simpa [hv0] using hz', by simpa using hj'⟩
  · -- Case B: 3 ≤ I.card, N_cand = 0, isotropic vector z_iso
    have hNt0 : N_t = 0 := by
      rw [hNc0, mul_zero] at hN_rel
      exact (mul_eq_zero.mp hN_rel.symm).resolve_left (pow_ne_zero 2 hΔ)
    have hΔtQ : (Δ_t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔt_ne
    let x_Q : Fin p.1 → ℚ := fun i => (u₀_t i : ℚ) / (Δ_t : ℚ) + (z_iso i : ℚ)
    have hx_Q : quadEval p 1 x_Q = 0 := by
      have hcs := two_mul_quadEval_complete_square p I hker hin x_Q
      have hNt0Q : ((matQ (quadMat p) u₀_t - 2 * Δ_t ^ 2 * quadConst p : ℤ) : ℚ) = 0 := by exact_mod_cast hNt0
      dsimp only at hcs
      change 2 * (Δ_t : ℚ) ^ 2 * quadEval p 1 x_Q =
        (∑ i : Fin p.1, ∑ j : Fin p.1,
          (quadMat p i j : ℚ) * ((Δ_t : ℚ) * x_Q i - (u₀_t i : ℚ)) * ((Δ_t : ℚ) * x_Q j - (u₀_t j : ℚ))) -
        ((matQ (quadMat p) u₀_t - 2 * Δ_t ^ 2 * quadConst p : ℤ) : ℚ) at hcs
      rw [hNt0Q, sub_zero] at hcs
      have hdx : ∀ i : Fin p.1, (Δ_t : ℚ) * x_Q i - (u₀_t i : ℚ) = (Δ_t : ℚ) * (z_iso i : ℚ) := fun i => by
        dsimp [x_Q]; field_simp [hΔtQ]; ring
      simp_rw [hdx] at hcs
      have h0 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ_t : ℚ) * (z_iso i : ℚ)) * ((Δ_t : ℚ) * (z_iso j : ℚ)) = 0 := by
        have hzQ : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z_iso i : ℚ) * (z_iso j : ℚ) = 0 := by
          exact_mod_cast hz_iso
        have hfac : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ_t : ℚ) * (z_iso i : ℚ)) * ((Δ_t : ℚ) * (z_iso j : ℚ)) =
            (Δ_t : ℚ) ^ 2 * ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z_iso i : ℚ) * (z_iso j : ℚ) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, hzQ, mul_zero]
      rw [h0] at hcs
      exact (mul_eq_zero.mp hcs).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔtQ))
    have hsmooth : ∃ j : Fin p.1, ∑ r : Fin p.1, (quadMat p j r : ℚ) * x_Q r + (quadLin p j : ℚ) ≠ 0 := by
      refine ⟨j_iso, ?_⟩
      have hMu : ∑ r : Fin p.1, (quadMat p j_iso r : ℚ) * (u₀_t r : ℚ) = -((Δ_t : ℚ) * (quadLin p j_iso : ℚ)) := by
        exact_mod_cast mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin j_iso
      have heq : ∑ r : Fin p.1, (quadMat p j_iso r : ℚ) * x_Q r + (quadLin p j_iso : ℚ) =
          ∑ r : Fin p.1, (quadMat p j_iso r : ℚ) * (z_iso r : ℚ) := by
        dsimp [x_Q]; simp_rw [mul_add, Finset.sum_add_distrib, mul_div_assoc', ← Finset.sum_div, hMu]
        field_simp [hΔtQ]; ring
      rw [heq]; exact_mod_cast hg_iso
    refine exists_prime_lift_rank3 p I (by rw [hcard]; omega) hΔt_ne hker hin x_Q hx_Q hsmooth SList hSList F hF ?_ N_bound
    intro q hq hqS
    by_cases hq_d : q ∣ (2 * Δ.natAbs * (∑ r : Fin p.1, quadMat p j_iso r * z_iso r).natAbs)
    · obtain ⟨x₀, hx₀⟩ := hloc_B q hq hqS hq_d
      exact smooth_of_iso_local p z_iso hz_iso j_iso hg_iso q hq x₀ hx₀
    · have hΔt_dvd_nat : Δ_t.natAbs ∣ Δ.natAbs ^ I_list.length := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_pow]
        simpa [Int.natAbs_pow] using Int.dvd_natAbs.mpr hΔt_dvd
      have hΔq : ¬ (q : ℤ) ∣ Δ_t := fun hd =>
        hq_d (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow (dvd_trans (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) hΔt_dvd_nat)) 2) _)
      have hgq : ¬ (q : ℤ) ∣ (∑ r : Fin p.1, quadMat p j_iso r * z_iso r) := fun hd =>
        hq_d (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) _)
      obtain ⟨z, hz1, hz2⟩ := smooth_of_iso_unramified p I hker hin hNt0 z_iso hz_iso j_iso q hq hΔq hgq
      exact ⟨0, z, j_iso, by simpa using hz1, by simpa using hz2⟩

/-- Converse: any maximal invertible principal minor `I` of `quadMat p` yields a valid certificate
`(I_list, Δ, adj)` with `Δ = minorDet (quadMat p) I` and `certN = N_true`! -/
lemma exists_cert_of_minor (p : QuadInput) (I : Finset (Fin p.1))
    (hI_det : minorDet (quadMat p) I ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0) :
    ∃ (I_list : List ℕ) (adj : List (List ℤ)),
      I_list.Nodup ∧ (∀ x ∈ I_list, x < p.1) ∧ I_list.length = I.card ∧
      (∀ i : Fin p.1, i.1 ∈ I_list ↔ i ∈ I) ∧
      (∀ a < I_list.length, ∀ b < I_list.length,
        ((List.range I_list.length).map (fun c =>
          quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
        if a = b then minorDet (quadMat p) I else 0) ∧
      (∀ k < p.1, ∀ i < p.1,
        ((List.range p.1).map (fun j => quadMatNat p i j * certKerVec p I_list (minorDet (quadMat p) I) adj k j)).sum = 0) ∧
      (∀ k < p.1,
        ((List.range p.1).map (fun j => quadLinNat p j * certKerVec p I_list (minorDet (quadMat p) I) adj k j)).sum = 0) ∧
      certN p I_list (minorDet (quadMat p) I) adj =
        matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) - 2 * (minorDet (quadMat p) I) ^ 2 * quadConst p := by
  classical
  let L_fin : List (Fin p.1) := I.toList
  let I_list : List ℕ := L_fin.map Fin.val
  have hnd : I_list.Nodup := (Finset.nodup_toList I).map Fin.val_injective
  have hlt : ∀ x ∈ I_list, x < p.1 := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.2
  have hlen : I_list.length = I.card := by simp [I_list, L_fin]
  have hmem : ∀ i : Fin p.1, i.1 ∈ I_list ↔ i ∈ I := fun i => by
    simp only [I_list, L_fin, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨j, hj, hjeq⟩; exact (Fin.ext hjeq) ▸ hj
    · intro hi; exact ⟨i, hi, rfl⟩
  let getI : ℕ → Option I := fun a =>
    if h : a < I_list.length then
      some ⟨⟨I_list[a], hlt _ (List.getElem_mem h)⟩, (hmem _).mp (List.getElem_mem h)⟩
    else none
  let adj : List (List ℤ) := (List.range I_list.length).map fun a =>
    (List.range I_list.length).map fun b =>
      match getI a, getI b with
      | some ia, some ib => (minorMat (quadMat p) I).adjugate ia ib
      | _, _ => 0
  have hadj_eq : ∀ (a : ℕ) (ha : a < I_list.length) (b : ℕ) (hb : b < I_list.length),
      certAdjEntry adj a b =
        (minorMat (quadMat p) I).adjugate
          ⟨⟨I_list[a], hlt _ (List.getElem_mem ha)⟩, (hmem _).mp (List.getElem_mem ha)⟩
          ⟨⟨I_list[b], hlt _ (List.getElem_mem hb)⟩, (hmem _).mp (List.getElem_mem hb)⟩ := by
    intro a ha b hb
    unfold certAdjEntry
    simp [adj, ha, hb, getI]
  let e : Fin I_list.length ≃ I :=
    { toFun := fun a => ⟨⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩, (hmem _).mp (List.getElem_mem a.2)⟩
      invFun := fun i =>
        let h := List.mem_iff_getElem.mp ((hmem i.1).mpr i.2)
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun a => Fin.ext (by
        have h := List.mem_iff_getElem.mp ((hmem ⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩).mpr
          ((hmem ⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩).mp (List.getElem_mem a.2)))
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have heq_f : (⟨h.choose, h.choose_spec.1⟩ : Fin I_list.length) = a :=
          hinj (a₁ := ⟨h.choose, h.choose_spec.1⟩) (a₂ := a) h.choose_spec.2
        exact congrArg Fin.val heq_f)
      right_inv := fun i => Subtype.ext (Fin.ext (by
        have h := List.mem_iff_getElem.mp ((hmem i.1).mpr i.2)
        exact h.choose_spec.2)) }
  have hinv : ∀ a < I_list.length, ∀ b < I_list.length,
      ((List.range I_list.length).map (fun c =>
        quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
      if a = b then minorDet (quadMat p) I else 0 := by
    intro a ha b hb
    rw [list_range_map_sum_eq_fin_sum]
    have h1 : ∑ c : Fin I_list.length, quadMatNat p (I_list[a]?.getD 0) (I_list[c.1]?.getD 0) * certAdjEntry adj c.1 b =
        ∑ j : I, (minorMat (quadMat p) I) (e ⟨a, ha⟩) j * (minorMat (quadMat p) I).adjugate j (e ⟨b, hb⟩) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem c.2, Option.getD_some,
        hadj_eq c.1 c.2 b hb, minorMat, Matrix.of_apply]
      rw [← quadMatNat_eq_quadMat' p (e ⟨a, ha⟩).1 (e c).1]; rfl
    rw [h1]
    change (minorMat (quadMat p) I * (minorMat (quadMat p) I).adjugate) (e ⟨a, ha⟩) (e ⟨b, hb⟩) = _
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp [minorDet]
    · have hne : e ⟨a, ha⟩ ≠ e ⟨b, hb⟩ := fun h => hab (congrArg Fin.val (e.injective h))
      simp [hab, hne]
  have hker_eq : ∀ k j : Fin p.1, certKerVec p I_list (minorDet (quadMat p) I) adj k.1 j.1 =
      kerVec (quadMat p) I k j := by
    intro k j
    by_cases hk : k ∈ I
    · have hk_in : k.1 ∈ I_list := (hmem k).mpr hk
      simp [certKerVec, hk_in, kerVec, hk]
    · have hk_not : k.1 ∉ I_list := fun h => hk ((hmem k).mp h)
      by_cases hjk : j = k
      · subst hjk; simp [certKerVec, hk_not, kerVec, hk]
      · have hjk' : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        by_cases hj : j ∈ I
        · obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.mp ((hmem j).mpr hj)
          have hidx : certIdxOf I_list j.1 = some a := (certIdxOf_some_iff hnd _ _).mpr ⟨ha, ha_eq⟩
          have hnot_c : I_list.contains k.1 = false := by
            rw [Bool.eq_false_iff]; intro h; exact hk_not (List.contains_iff_mem.mp h)
          simp only [certKerVec, hnot_c, Bool.false_eq_true, hjk', hidx, ↓reduceIte, kerVec, hk, hjk, hj, ↓reduceDIte]
          rw [list_range_map_sum_eq_fin_sum]; congr 1
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [List.getElem?_eq_getElem b.2, Option.getD_some, hadj_eq a ha b.1 b.2]
          have hia : (⟨⟨I_list[a], hlt _ (List.getElem_mem ha)⟩, (hmem _).mp (List.getElem_mem ha)⟩ : I) = ⟨j, hj⟩ :=
            Subtype.ext (Fin.ext ha_eq)
          rw [hia, ← quadMatNat_eq_quadMat' p (e b).1 k]; rfl
        · have hj_none : certIdxOf I_list j.1 = none := (certIdxOf_none_iff I_list j.1).mpr (fun h => hj ((hmem j).mp h))
          simp [certKerVec, hk_not, hjk', hj_none, kerVec, hk, hjk, hj]
  have hker_c : ∀ k < p.1, ∀ i < p.1,
      ((List.range p.1).map (fun j => quadMatNat p i j * certKerVec p I_list (minorDet (quadMat p) I) adj k j)).sum = 0 := by
    intro k hk i hi
    rw [list_range_map_sum_eq_fin_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hker ⟨k, hk⟩ ⟨i, hi⟩)
    rw [quadMatNat_eq_quadMat' p ⟨i, hi⟩ j, hker_eq ⟨k, hk⟩ j]
  have hin_c : ∀ k < p.1,
      ((List.range p.1).map (fun j => quadLinNat p j * certKerVec p I_list (minorDet (quadMat p) I) adj k j)).sum = 0 := by
    intro k hk
    rw [list_range_map_sum_eq_fin_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hin ⟨k, hk⟩)
    rw [quadLinNat_eq_quadLin' p j, hker_eq ⟨k, hk⟩ j]
  have hbridge := cert_valid_bridge p I_list (minorDet (quadMat p) I) adj hnd hlt hI_det hinv hker_c hin_c
  have hI_eq : listToFinsetFin p.1 I_list = I := by
    ext i; simp [listToFinsetFin, List.contains_iff_mem, hmem]
  have hN_eq : certN p I_list (minorDet (quadMat p) I) adj =
      matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) - 2 * (minorDet (quadMat p) I) ^ 2 * quadConst p := by
    have h := hbridge.2.2.2.2.2
    rw [hI_eq] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hI_det) h
  exact ⟨I_list, adj, hnd, hlt, hlen, hmem, hinv, hker_c, hin_c, hN_eq⟩

end CertBridge

end PrimeQuadraticDecision

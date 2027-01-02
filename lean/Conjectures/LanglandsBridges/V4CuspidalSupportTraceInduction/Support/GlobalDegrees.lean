import Mathlib
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Roots
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Equations
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.LocalCenter
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Degree

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.GlobalOrbit.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section LatticeProj

/-- For any subgroup `L ≤ (Fin s → ℤ)`, there exist `m : ℕ`, a `ℤ`-basis `v : Fin m → L`,
and a coordinate selection `ι : Fin m → Fin s` such that `t ↦ (l ↦ (∑ k, t k • v k).val (ι l))`
is injective and `∀ x ∈ L, (∀ l, x (ι l) = 0) → x = 0`. -/
lemma free_subgroup_proj {s : ℕ} (L : AddSubgroup (Fin s → ℤ)) :
    ∃ (m : ℕ) (v : Fin m → Fin s → ℤ) (ι : Fin m → Fin s),
      (∀ k, v k ∈ L) ∧
      (∀ x ∈ L, ∃ t : Fin m → ℤ, x = ∑ k : Fin m, t k • v k) ∧
      Function.Injective (fun t : Fin m → ℤ => fun l : Fin m => ∑ k : Fin m, t k * v k (ι l)) ∧
      (∀ x ∈ L, (∀ l : Fin m, x (ι l) = 0) → x = 0) := by
  classical
  let M : Submodule ℤ (Fin s → ℤ) := L.toIntSubmodule
  have : Module.Free ℤ M := inferInstance
  have : Module.Finite ℤ M := inferInstance
  let m : ℕ := Module.finrank ℤ M
  let bM : Module.Basis (Fin m) ℤ M := Module.finBasis ℤ M
  let v : Fin m → Fin s → ℤ := fun k => (bM k).val
  have hv_mem : ∀ k, v k ∈ L := fun k => (bM k).property
  have hv_span : ∀ x ∈ L, ∃ t : Fin m → ℤ, x = ∑ k : Fin m, t k • v k := fun x hx => by
    refine ⟨bM.repr ⟨x, hx⟩, ?_⟩
    have h := congrArg Subtype.val (bM.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h; exact h.symm
  let JQ : Matrix (Fin m) (Fin s) ℚ := Matrix.of fun k j => (v k j : ℚ)
  have hJQ_li : LinearIndependent ℚ (fun k : Fin m => fun j : Fin s => JQ k j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Clear denominators using lcm of den!
    let denP : ℕ := ∏ k : Fin m, (c k).den
    have hden_pos : 0 < denP := Finset.prod_pos fun k _ => (c k).pos
    let cz : Fin m → ℤ := fun k => (c k * denP).num
    have hcz_eq : ∀ k : Fin m, (cz k : ℚ) = c k * denP := fun k => by
      have hdvd : (c k).den ∣ denP := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
      obtain ⟨q0, hq0⟩ := hdvd
      have hmul : c k * denP = ((c k).num * q0 : ℤ) := by
        rw [hq0, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; rfl
      rw [show cz k = (c k).num * q0 by dsimp [cz]; rw [hmul, Rat.num_intCast], hmul]
    have hsumZ : ∑ k : Fin m, cz k • bM k = 0 := by
      apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      funext j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, JQ, Matrix.of_apply] at hj
      have hjQ : ∑ k : Fin m, (cz k : ℚ) * (v k j : ℚ) = 0 := by
        simp_rw [hcz_eq]
        calc ∑ k : Fin m, c k * (denP : ℚ) * (v k j : ℚ)
            = (denP : ℚ) * ∑ k : Fin m, c k * (v k j : ℚ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hj, mul_zero]
      have : ((∑ k : Fin m, cz k * v k j : ℤ) : ℚ) = 0 := by push_cast; exact hjQ
      have hZ : ∑ k : Fin m, cz k * v k j = 0 := by exact_mod_cast this
      show (∑ i : Fin m, cz i • (bM i).val) j = 0
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hZ
    have hcz0 : ∀ k, cz k = 0 := Fintype.linearIndependent_iff.mp bM.linearIndependent cz hsumZ
    intro k
    have := hcz_eq k; rw [hcz0 k, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (Nat.cast_ne_zero.mpr hden_pos.ne')
  obtain ⟨r', eqv, hdet⟩ := exists_pivot_cols JQ hJQ_li
  let ι : Fin m → Fin s := fun l => eqv (Sum.inr l)
  let MQ : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun k l => JQ k (ι l)
  have hMQ_unit : IsUnit MQ := (Matrix.isUnit_iff_isUnit_det MQ).mpr hdet
  have hinj : Function.Injective (fun t : Fin m → ℤ => fun l : Fin m => ∑ k : Fin m, t k * v k (ι l)) := by
    intro t1 t2 heq
    have hvec : Matrix.vecMul (fun k => (t1 k - t2 k : ℚ)) MQ = 0 := by
      funext l
      have hl := congrFun heq l
      simp only [Matrix.vecMul, dotProduct, MQ, Matrix.of_apply, JQ, Pi.zero_apply]
      have : ((∑ k : Fin m, (t1 k - t2 k) * v k (ι l) : ℤ) : ℚ) = 0 := by
        exact_mod_cast (by simp_rw [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hl)
      simpa [sub_mul] using this
    have h0 : (fun k => (t1 k - t2 k : ℚ)) = 0 := by
      obtain ⟨U, hU⟩ := hMQ_unit
      have := congrArg (fun u => Matrix.vecMul u U.inv) hvec
      rw [Matrix.vecMul_vecMul, ← hU, U.val_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at this
      exact this
    funext k
    have : ((t1 k - t2 k : ℤ) : ℚ) = 0 := by simpa using congrFun h0 k
    exact sub_eq_zero.mp (by exact_mod_cast this)
  have hker : ∀ x ∈ L, (∀ l : Fin m, x (ι l) = 0) → x = 0 := fun x hx h0 => by
    obtain ⟨t, rfl⟩ := hv_span x hx
    have ht0 : t = 0 := hinj (funext fun l => by
      have := h0 l
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this)
    simp [ht0]
  exact ⟨m, v, ι, hv_mem, hv_span, hinj, hker⟩

end LatticeProj

section GlobalOrbits

/-- Saturated root-span subgroup `Qsat` of `X = Fin r → ℤ`: elements killed by every `ℤ`-linear
functional vanishing on all coroots/roots `d.1` (`d ∈ D`). -/
def qSat {r : ℕ} (D : Finset (TcV.X r × TcV.X r)) : AddSubgroup (TcV.X r) :=
  { carrier := {x | ∀ e : TcV.X r →+ ℤ, (∀ d ∈ D, e d.1 = 0) → e x = 0}
    zero_mem' := fun e _ => map_zero e, add_mem' := fun hx hy e he => by rw [map_add, hx e he, hy e he, add_zero]
    neg_mem' := fun hx e he => by rw [map_neg, hx e he, neg_zero] }

/-- If `w i - w j ∉ qSat D`, then every `g ∈ (Matrix (Fin n) (Fin n) R)ˣ` satisfying `S` has
`g.val i j = 0`. -/
lemma entry_zero_of_not_qSat (p n r : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {B : Type} [Field B] [CharP B p] [IsAlgClosed B] [Infinite B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    {i j : Fin n} (hnot : w i - w j ∉ qSat D)
    {R : Type} [Field R] [CharP R p]
    {g : (Matrix (Fin n) (Fin n) R)ˣ}
    (hg : ∀ q ∈ S, eval₂ (Int.castRingHom R) (cdMat g.val g.inv) q = 0) :
    g.val i j = 0 := by
  classical
  have hex : ∃ e : TcV.X r →+ ℤ, (∀ d ∈ D, e d.1 = 0) ∧ e (w i - w j) ≠ 0 := by
    by_contra! hall; exact hnot hall
  obtain ⟨e, heD, hene⟩ := hex
  have hvan : ∀ x ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat x.val x.inv)
      (X (true, i, j) : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) = 0 := fun x hx => by
    -- Pick c : Bˣ with c ^ e (w i - w j) ≠ 1 using Infinite B!
    let k : ℕ := (e (w i - w j)).natAbs
    have hk_pos : 0 < k := Int.natAbs_pos.mpr hene
    have hex_c : ∃ c : Bˣ, c ^ e (w i - w j) ≠ 1 := by
      have hne_poly : (Polynomial.X ^ k - 1 : Polynomial B) ≠ 0 := fun h0 => by
        have := congrArg (fun q => q.coeff k) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hk_pos.ne'] at this
      have hfin : {b : B | b ^ k = 1}.Finite :=
        ((Polynomial.X ^ k - 1 : Polynomial B).roots.toFinset.finite_toSet).subset fun b hb => by
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne_poly, Polynomial.IsRoot.def]
          simp [show b ^ k = 1 from hb]
      have hfin0 : (insert (0 : B) {b : B | b ^ k = 1}).Finite := hfin.insert 0
      obtain ⟨b', hb'⟩ := (Set.infinite_univ.sdiff hfin0).nonempty
      have hb'_ne : b' ≠ 0 := fun hz => hb'.2 (by rw [hz]; exact Set.mem_insert 0 _)
      have hb'_pk : b' ^ k ≠ 1 := fun h1 => hb'.2 (Set.mem_insert_of_mem _ h1)
      refine ⟨Units.mk0 b' hb'_ne, fun heq => hb'_pk ?_⟩
      have hval := congrArg Units.val heq
      rw [Units.val_zpow_eq_zpow_val, Units.val_one] at hval
      rcases Int.natAbs_eq (e (w i - w j)) with hp | hn
      · rw [hp, zpow_natCast] at hval; exact hval
      · rw [hn, zpow_neg, zpow_natCast, inv_eq_one] at hval; exact hval
    obtain ⟨c, hc⟩ := hex_c
    let t0 : Fin r → Bˣ := fun l => c ^ e (Pi.single l 1)
    have hprod_zpow : ∀ {α : Type} (s : Finset α) (f : α → ℤ),
        ∏ l ∈ s, c ^ f l = c ^ ∑ l ∈ s, f l := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    have hev_t0 : ∀ a : TcV.X r, TcV.ev t0 a = c ^ e a := fun a => by
      have ha : a = ∑ l : Fin r, a l • Pi.single l (1 : ℤ) := by
        funext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [ha, map_sum]
      unfold TcV.ev
      refine Eq.trans ?_ (hprod_zpow Finset.univ (fun x => e (a x • Pi.single x (1 : ℤ))))
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp only [t0]; rw [← zpow_mul, map_zsmul, smul_eq_mul, mul_comm]
    have ht0_D : ∀ d ∈ D, TcV.ev t0 d.1 = 1 := fun d hd => by
      rw [hev_t0, heD d hd, zpow_zero]
    have hcomm := central_torus_comm_of_eqs p n r hS hmd ((hS x).mp hx) ht0_D
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hcomm.eq
    rw [TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hdiff : x.val i j * ((TcV.ev t0 (w j)).val - (TcV.ev t0 (w i)).val) = 0 := by
      rw [mul_sub]; exact sub_eq_zero.mpr (by rw [h, mul_comm])
    have hne : (TcV.ev t0 (w j)).val - (TcV.ev t0 (w i)).val ≠ 0 := fun hz => by
      have heq : TcV.ev t0 (w i) = TcV.ev t0 (w j) := Units.ext (sub_eq_zero.mp hz).symm
      rw [hev_t0, hev_t0] at heq
      apply hc; rw [map_sub, zpow_sub, heq, mul_inv_cancel]
    simpa [cdMat] using (mul_eq_zero.mp hdiff).resolve_right hne
  simpa [cdMat] using int_eqs_van p n hS hvan hg

/-- `σ g` preserves the equivalence relation `w i - w j ∈ qSat D`. -/
lemma sigma_preserves_qSat (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hσ_G' : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    {i j : Fin n} (hij : w i - w j ∈ qSat D) :
    w (σ g i) - w (σ g j) ∈ qSat D := by
  classical
  let B := AlgebraicClosure F
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  haveI : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
  -- Use q := RatFunc.X mapped to Bˣ (infinite multiplicative order!).
  let qB : Bˣ := Units.mk0 (algebraMap (RatFunc (ZMod p)) B RatFunc.X)
    ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  have hqB_inj : Function.Injective (fun m : ℤ => qB ^ m) := fun m1 m2 heq => by
    dsimp only at heq
    by_contra hne
    have h1 : qB ^ (m1 - m2) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have h2 : (RatFunc.X : RatFunc (ZMod p)) ^ (m1 - m2) = 1 := by
      apply (algebraMap (RatFunc (ZMod p)) B).injective
      simpa [qB, Units.val_zpow_eq_zpow_val] using congrArg Units.val h1
    let k : ℕ := (m1 - m2).natAbs
    have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have h3 : (RatFunc.X : RatFunc (ZMod p)) ^ k = 1 := by
      rcases Int.natAbs_eq (m1 - m2) with hp | hn
      · rw [hp, zpow_natCast] at h2; exact h2
      · rw [hn, zpow_neg, zpow_natCast, inv_eq_one] at h2; exact h2
    have h4 : (Polynomial.X : Polynomial (ZMod p)) ^ k = 1 := by
      apply (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)))
      simpa [RatFunc.algebraMap_X] using h3
    have := congrArg Polynomial.natDegree h4
    simp at this; omega
  intro e' he'D
  let t0 : Fin r → Bˣ := fun l => qB ^ e' (Pi.single l 1)
  have hprod_zpow : ∀ {α : Type} (s : Finset α) (f : α → ℤ),
      ∏ l ∈ s, qB ^ f l = qB ^ ∑ l ∈ s, f l := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hev_t0 : ∀ a : TcV.X r, TcV.ev t0 a = qB ^ e' a := fun a => by
    have ha : a = ∑ l : Fin r, a l • Pi.single l (1 : ℤ) := by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [ha, map_sum]
    unfold TcV.ev
    refine Eq.trans ?_ (hprod_zpow Finset.univ (fun x => e' (a x • Pi.single x (1 : ℤ))))
    refine Finset.prod_congr rfl fun l _ => by
      dsimp only [t0]; rw [← zpow_mul, map_zsmul, smul_eq_mul, mul_comm]
  obtain ⟨z, hzG, hz_val⟩ := hmd.2.2.2.2.1 t0
  have hz_cent : (⟨z, hzG⟩ : G) ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr fun ⟨x, hx⟩ => Subtype.ext (Units.ext ?_)
    have hc := central_torus_comm_of_eqs p n r hS hmd ((hS x).mp hx)
      (fun d hd => by rw [hev_t0, he'D d hd, zpow_zero])
    exact (hz_val ▸ hc).eq
  obtain ⟨y, hyG, hy_eq⟩ := hσ_G' g⁻¹ z hzG
  have hy_cent : (⟨y, hyG⟩ : G) ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr fun ⟨u, hu⟩ => Subtype.ext (Units.ext ?_)
    obtain ⟨u', hu'G, hu'_eq⟩ := hσ_G' g u hu
    have hc := congrArg (fun a : G => a.val.val) (Subgroup.mem_center_iff.mp hz_cent ⟨u', hu'G⟩)
    ext a c
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (σ g a) (σ g c)) hc
    change (u'.val * z.val) (σ g a) (σ g c) = (z.val * u'.val) (σ g a) (σ g c) at h1
    change (u.val * y.val) a c = (y.val * u.val) a c
    simp only [Matrix.mul_apply] at h1 ⊢
    have hp1 : ∑ k : Fin n, u'.val (σ g a) k * z.val k (σ g c) =
        ∑ k : Fin n, u'.val (σ g a) (σ g k) * z.val (σ g k) (σ g c) :=
      (Equiv.sum_comp (σ g) _).symm
    have hp2 : ∑ k : Fin n, z.val (σ g a) k * u'.val k (σ g c) =
        ∑ k : Fin n, z.val (σ g a) (σ g k) * u'.val (σ g k) (σ g c) :=
      (Equiv.sum_comp (σ g) _).symm
    rw [hp1, hp2] at h1
    have hy_v : ∀ a1 a2, y.val a1 a2 = z.val (σ g a1) (σ g a2) := fun a1 a2 => by
      have := hy_eq (σ g a1) (σ g a2); simpa [show σ g⁻¹ (σ g a1) = a1 by simp,
        show σ g⁻¹ (σ g a2) = a2 by simp] using this
    simpa [hu'_eq, hy_v] using h1
  obtain ⟨t1, hy_T, ht1_D⟩ := (center_iff_torus hmd ⟨y, hyG⟩).mp hy_cent
  have ht1_eq : ∀ a : Fin n, TcV.ev t1 (w a) = qB ^ e' (w (σ g a)) := fun a => by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a a) hy_T
    have hy_v : y.val a a = z.val (σ g a) (σ g a) := by
      have := hy_eq (σ g a) (σ g a); simpa [show σ g⁻¹ (σ g a) = a by simp] using this
    rw [hy_v, hz_val, TcV.T, TcV.T, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
    exact (Units.ext h).symm.trans (hev_t0 _)
  -- Construct e'' : TcV.X r →+ ℤ via hmd.2.2.2.1!
  choose c_w hc_w using fun l : Fin r => hmd.2.2.2.1 (Pi.single l 1)
  let e'' : TcV.X r →+ ℤ :=
    { toFun := fun x => ∑ l : Fin r, x l * ∑ a : Fin n, c_w l a * e' (w (σ g a))
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib] }
  have he''_ev : ∀ x : TcV.X r, TcV.ev t1 x = qB ^ e'' x := fun x => by
    have hx : x = ∑ l : Fin r, x l • Pi.single l (1 : ℤ) := by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : ∀ l : Fin r, TcV.ev t1 (Pi.single l 1) = qB ^ ∑ a : Fin n, c_w l a * e' (w (σ g a)) := fun l => by
      have hprod : ∏ a : Fin n, TcV.ev t1 (w a) ^ c_w l a = TcV.ev t1 (Pi.single l 1) := by
        unfold TcV.ev
        have hpz : ∀ (s : Finset (Fin r)) (f : Fin r → Bˣ) (m : ℤ),
            (∏ k ∈ s, f k) ^ m = ∏ k ∈ s, f k ^ m := fun s f m => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b s hb ih => rw [Finset.prod_insert hb, Finset.prod_insert hb, mul_zpow, ih]
        simp_rw [hpz, ← zpow_mul]; rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hps : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
            ∏ a ∈ s, t1 k ^ f a = t1 k ^ ∑ a ∈ s, f a := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, zpow_add, ih]
        rw [hps]; congr 1
        have := (hc_w l k).symm
        simpa [mul_comm] using this
      rw [← hprod]; simp_rw [ht1_eq, ← zpow_mul]
      rw [hprod_zpow Finset.univ (fun a => e' (w (σ g a)) * c_w l a)]
      congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    unfold TcV.ev
    calc ∏ l : Fin r, t1 l ^ x l
        = ∏ l : Fin r, TcV.ev t1 (Pi.single l 1) ^ x l :=
          Finset.prod_congr rfl fun l _ => by
            congr 1; unfold TcV.ev
            rw [Finset.prod_eq_single l (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
      _ = ∏ l : Fin r, qB ^ (x l * ∑ a : Fin n, c_w l a * e' (w (σ g a))) :=
          Finset.prod_congr rfl fun l _ => by rw [h1 l, ← zpow_mul, mul_comm]
      _ = qB ^ e'' x := hprod_zpow Finset.univ (fun l => x l * ∑ a : Fin n, c_w l a * e' (w (σ g a)))
  have he''_D : ∀ d ∈ D, e'' d.1 = 0 := fun d hd =>
    hqB_inj (by dsimp only; rw [← he''_ev, ht1_D d hd, zpow_zero])
  have he''_w : ∀ a : Fin n, e'' (w a) = e' (w (σ g a)) := fun a =>
    hqB_inj (by dsimp only; rw [← he''_ev, ht1_eq a])
  have := hij e'' he''_D
  rw [map_sub] at this ⊢
  rwa [he''_w i, he''_w j] at this

end GlobalOrbits

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.GlobalDeg.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section OrbitDegree

lemma ordAt_eq_ord {kF F : Type*} [Field kF] [Field F] [Algebra kF F]
    [Algebra (RatFunc kF) F] (hkF : IsGlobalFunctionField kF F)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) (cU : Fˣ) :
    let vP := placeEquiv hkF v
    haveI := v.property
    ordAt hkF vP (ideleGroupEquiv kF F (diagonalUnitsEmbedding hkF cU) vP) =
      Liuxiv.DiscreteValuationOrder.ord v.val.valuation cU := by
  intro vP
  haveI := v.property
  haveI : vP.valSubring.valuation.IsRankOneDiscrete := by
    have := isDiscreteValuationRing vP hkF; infer_instance
  haveI : (valuationAt vP).IsRankOneDiscrete := vP.localValuation_discrete hkF
  let g1 : v.val.ValueGroup := (Valuation.IsRankOneDiscrete.generator (valuationAt vP)).val
  let g2 : v.val.ValueGroup := (Valuation.IsRankOneDiscrete.generator v.val.valuation).val
  have hlt1 : g1 < 1 := Valuation.IsRankOneDiscrete.generator_lt_one (valuationAt vP)
  have hlt2 : g2 < 1 := Valuation.IsRankOneDiscrete.generator_lt_one v.val.valuation
  obtain ⟨y2, hy2⟩ := v.val.valuation_surjective g1
  have hy2n : y2 ≠ 0 := fun hz => by
    rw [hz, map_zero] at hy2
    exact (Units.zero_lt (Valuation.IsRankOneDiscrete.generator (valuationAt vP))).ne' hy2.symm
  let k1 := Liuxiv.DiscreteValuationOrder.ord v.val.valuation (Units.mk0 y2 hy2n)
  have hk1 : g2 ^ k1 = g1 := by
    rw [← hy2]; exact Liuxiv.DiscreteValuationOrder.pow_ord v.val.valuation (Units.mk0 y2 hy2n)
  obtain ⟨y1, hy1⟩ := vP.localValuation_surjective g2
  have hy1n : y1 ≠ 0 := fun hz => by
    rw [hz, map_zero] at hy1
    exact (Units.zero_lt (Valuation.IsRankOneDiscrete.generator v.val.valuation)).ne' hy1.symm
  let k2 := Liuxiv.DiscreteValuationOrder.ord (valuationAt vP) (Units.mk0 y1 hy1n)
  have hk2 : g1 ^ k2 = g2 := by
    rw [← hy1]; exact Liuxiv.DiscreteValuationOrder.pow_ord (valuationAt vP) (Units.mk0 y1 hy1n)
  have hlk_eq : g1 ^ (k2 * k1) = g1 := by rw [zpow_mul, hk2, hk1]
  have hpos1 : 0 < g1 := Units.zero_lt _
  have hpos2 : 0 < g2 := Units.zero_lt _
  have hlk : k2 * k1 = 1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · have hlt : g1 < g1 ^ (k2 * k1) :=
        calc g1 = g1 ^ (1 : ℤ) := (zpow_one g1).symm
          _ < g1 ^ (k2 * k1) := zpow_lt_zpow_right_of_lt_one₀ hpos1 hlt1 h
      exact hlt.ne' hlk_eq
    · have hlt : g1 ^ (k2 * k1) < g1 :=
        calc g1 ^ (k2 * k1) < g1 ^ (1 : ℤ) := zpow_lt_zpow_right_of_lt_one₀ hpos1 hlt1 h
          _ = g1 := zpow_one g1
      exact hlt.ne hlk_eq
  have hk1_pos : 0 < k1 := by
    by_contra hle; push Not at hle
    have hge : 1 ≤ g1 := by
      rw [← hk1]
      exact calc (1 : v.val.ValueGroup) = g2 ^ (0 : ℤ) := (zpow_zero g2).symm
        _ ≤ g2 ^ k1 := zpow_le_zpow_right_of_le_one₀ hpos2 hlt2.le hle
    exact hlt1.not_ge hge
  have hk1_1 : k1 = 1 := by
    have := Int.le_of_dvd one_pos ⟨k2, by rw [mul_comm]; exact hlk.symm⟩; omega
  have hg_eq : g1 = g2 := by rw [hk1_1, zpow_one] at hk1; exact hk1.symm
  apply (Liuxiv.DiscreteValuationOrder.pow_strictAnti (valuationAt vP)).injective
  dsimp only
  change g1 ^ ordAt hkF vP (ideleGroupEquiv kF F (diagonalUnitsEmbedding hkF cU) vP) =
    g1 ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation cU
  rw [show ordAt hkF vP (ideleGroupEquiv kF F (diagonalUnitsEmbedding hkF cU) vP) =
      Liuxiv.DiscreteValuationOrder.ord (valuationAt vP)
        (ideleGroupEquiv kF F (diagonalUnitsEmbedding hkF cU) vP) from rfl,
    show g1 ^ Liuxiv.DiscreteValuationOrder.ord (valuationAt vP)
        (ideleGroupEquiv kF F (diagonalUnitsEmbedding hkF cU) vP) =
      (valuationAt vP) (ideleGroupEquiv kF F (diagonalUnitsEmbedding hkF cU) vP).val from
      Liuxiv.DiscreteValuationOrder.pow_ord (valuationAt vP) _,
    hg_eq,
    show g2 ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation cU =
      v.val.valuation cU.val from
      Liuxiv.DiscreteValuationOrder.pow_ord v.val.valuation cU]
  exact (vP.valuation_algebraMap cU.val)

/-- Any element `x` in the closure of a subset `S ⊆ E` whose valuations all lie in `γ ^ ℤ ∪ {0}`
satisfies `x ≠ 0 → ∃ m : ℤ, Valued.v x = γ ^ m`. -/
lemma val_in_zpowers_of_mem_closure {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Valued E Γ] {γ : Γ} (hγ_pos : 0 < γ)
    {S : Set E} (hS : ∀ y ∈ S, y = 0 ∨ ∃ m : ℤ, Valued.v y = γ ^ m)
    {x : E} (hx : x ∈ closure S) (hx0 : x ≠ 0) :
    ∃ m : ℤ, Valued.v x = γ ^ m := by
  have hx_pos : 0 < Valued.v x := zero_lt_iff.mpr ((Valuation.ne_zero_iff Valued.v).mpr hx0)
  let ε : (Valued.v (R := E)).ValueGroup₀ˣ :=
    Units.mk0 (Valued.v.restrict x) (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr hx_pos))
  have hopen : IsOpen {y : E | Valued.v (y - x) < Valued.v x} := by
    rw [isOpen_iff_mem_nhds]; intro y hy
    refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨ε, fun _ hz => hz⟩) fun z hz => ?_
    have h1 : Valued.v (z - y) < Valued.v x := by
      have h0 := (Valuation.restrict_lt_iff_lt_embedding _).mp hz
      change Valued.v (z - y) < MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x) at h0
      rwa [Valuation.embedding_restrict] at h0
    change Valued.v (z - x) < Valued.v x
    rw [show z - x = (z - y) + (y - x) by ring]
    exact (Valued.v.map_add _ _).trans_lt (max_lt h1 hy)
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hx _ hopen (by simp [hx_pos])
  have hvy : Valued.v y = Valued.v x := by
    simpa [sub_add_cancel] using val_add_eq_right Valued.v hyU
  rcases hS y hyS with rfl | ⟨m, hm⟩
  · rw [map_zero] at hvy; exact absurd hvy.symm hx_pos.ne'
  · exact ⟨m, hvy.symm.trans hm⟩

/-- Value of `V.valuation (algebraMap F B y)` equals `γ ^ ord v y`. -/
lemma val_alg_eq_zpow {F : Type} [Field F]
    (v : ValuationSubring F) [v.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = v)
    (πF : Fˣ) (hπF : Liuxiv.DiscreteValuationOrder.ord v.valuation πF = 1)
    (y : Fˣ) :
    let B := AlgebraicClosure F
    let γ : V.ValueGroup := V.valuation (algebraMap F B πF.val)
    V.valuation (algebraMap F B y.val) = γ ^ Liuxiv.DiscreteValuationOrder.ord v.valuation y := by
  intro B γ
  let m : ℤ := Liuxiv.DiscreteValuationOrder.ord v.valuation y
  have hu_ord : Liuxiv.DiscreteValuationOrder.ord v.valuation (y * πF⁻¹ ^ m) = 0 := by
    rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow,
      Liuxiv.DiscreteValuationOrder.ord_inv, hπF]; omega
  have hu_le : v.valuation (y * πF⁻¹ ^ m).val ≤ 1 :=
    (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by omega)
  have hu_ge : v.valuation (y * πF⁻¹ ^ m)⁻¹.val ≤ 1 :=
    (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by
      rw [Liuxiv.DiscreteValuationOrder.ord_inv]; omega)
  have huB_le : V.valuation (algebraMap F B (y * πF⁻¹ ^ m).val) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (by
      change (y * πF⁻¹ ^ m).val ∈ V.comap (algebraMap F B); rw [hcomap]
      exact (v.valuation_le_one_iff _).mp hu_le)
  have huB_ge : V.valuation (algebraMap F B (y * πF⁻¹ ^ m)⁻¹.val) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (by
      change (y * πF⁻¹ ^ m)⁻¹.val ∈ V.comap (algebraMap F B); rw [hcomap]
      exact (v.valuation_le_one_iff _).mp hu_ge)
  have huB_eq : V.valuation (algebraMap F B (y * πF⁻¹ ^ m).val) = 1 := by
    apply le_antisymm huB_le
    have hinv : (V.valuation (algebraMap F B (y * πF⁻¹ ^ m).val))⁻¹ ≤ 1 := by
      simpa [map_inv₀] using huB_ge
    have hpos : 0 < V.valuation (algebraMap F B (y * πF⁻¹ ^ m).val) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff V.valuation).mpr
        ((map_ne_zero (algebraMap F B)).mpr (y * πF⁻¹ ^ m).ne_zero))
    exact (inv_le_one₀ hpos).mp hinv
  have hy_fac : y.val = (y * πF⁻¹ ^ m).val * πF.val ^ m := by
    have hU : y = (y * πF⁻¹ ^ m) * πF ^ m := by group
    calc y.val = ((y * πF⁻¹ ^ m) * πF ^ m).val := congrArg Units.val hU
      _ = (y * πF⁻¹ ^ m).val * (πF ^ m).val := Units.val_mul _ _
      _ = (y * πF⁻¹ ^ m).val * πF.val ^ m := by rw [Units.val_zpow_eq_zpow_val]
  rw [hy_fac, map_mul, map_zpow₀, map_mul, map_zpow₀, huB_eq, one_mul]

/-- The unique exponent `m : ℤ` with `Valued.v u = γ ^ m`, or `0` if none exists. -/
def valOrdAt {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Valued E Γ] (γ : Γ) (u : E) : ℤ :=
  open Classical in
  if h : ∃ m : ℤ, Valued.v u = γ ^ m then h.choose else 0

lemma valOrdAt_spec {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Valued E Γ] {γ : Γ} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    {u : E} {m : ℤ} (h : Valued.v u = γ ^ m) : valOrdAt γ u = m := by
  classical
  have hex : ∃ k : ℤ, Valued.v u = γ ^ k := ⟨m, h⟩
  rw [show valOrdAt γ u = hex.choose from dif_pos hex]
  exact (zpow_right_strictAnti₀ hγ_pos hγ_lt1).injective (hex.choose_spec.symm.trans h)

lemma valOrdAt_mul {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Valued E Γ] {γ : Γ} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    {u1 u2 : E} (h1 : ∃ m : ℤ, Valued.v u1 = γ ^ m) (h2 : ∃ m : ℤ, Valued.v u2 = γ ^ m) :
    valOrdAt γ (u1 * u2) = valOrdAt γ u1 + valOrdAt γ u2 := by
  obtain ⟨m1, hm1⟩ := h1; obtain ⟨m2, hm2⟩ := h2
  rw [valOrdAt_spec hγ_pos hγ_lt1 hm1, valOrdAt_spec hγ_pos hγ_lt1 hm2]
  exact valOrdAt_spec hγ_pos hγ_lt1 (by rw [map_mul, hm1, hm2, ← zpow_add₀ hγ_pos.ne'])

lemma valOrdAt_eq_zero_of_one {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Valued E Γ] {γ : Γ} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    {u : E} (h : Valued.v u = 1) : valOrdAt γ u = 0 :=
  valOrdAt_spec hγ_pos hγ_lt1 (by simpa using h)

private lemma cont_finset_sum {X R ι : Type*} [TopologicalSpace X] [AddCommMonoid R]
    [TopologicalSpace R] [ContinuousAdd R] (s : Finset ι) (f : ι → X → R)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_prod {X R ι : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) (f : ι → X → R)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Valuation of a finite sum is `≤ 1` if every term has valuation `≤ 1`. -/
private lemma val_sum_le_one {R Γ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation R Γ) (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, val (f i) ≤ 1) : val (∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (val.map_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Principal degree cancellation helper extracted to keep `orbit_degFull` well within heartbeats. -/
private lemma finsum_degree_eq_zero_of_det_eq {p n r : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH_eqs : ∀ v (g : (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ),
      g ∈ H v → ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0)
    (O_orb : Finset (Fin n))
    (hblock_R : ∀ {R : Type} [Field R] [CharP R p] (u : (Matrix (Fin n) (Fin n) R)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom R) (cdMat u.val u.inv) q = 0) →
      ∀ i j0, ¬ (i ∈ O_orb ↔ j0 ∈ O_orb) → u.val i j0 = 0)
    (hdet_mul : ∀ {R : Type} [Field R] [CharP R p] (u1 u2 : (Matrix (Fin n) (Fin n) R)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom R) (cdMat u1.val u1.inv) q = 0) →
      ((u1 * u2).val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det =
      (u1.val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det *
      (u2.val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det)
    (hchar_E : ∀ v, CharP (V v).valuation.Completion p)
    (χv : ∀ v, H v →* ((V v).valuation.Completion)ˣ)
    (hχ_val : ∀ v (g : H v), (χv v g).val = (g.val.val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det)
    (γ : ∀ v, (V v).ValueGroup)
    (hγ_bd : ∀ v, 0 < γ v ∧ γ v < 1)
    (hval_F : ∀ v (y : Fˣ),
      Valued.v ((UniformSpace.Completion.coeRingHom.comp
        (WithVal.equiv (V v).valuation).symm.toRingHom) (algebraMap F (AlgebraicClosure F) y.val)) =
        haveI := v.property; γ v ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (b : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite)
    (y : Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (hb : ∀ v, (b v).val.val = (j v).val *
      (Matrix.of fun a c => (↑(WithVal.toVal (V v).valuation (y a c)) : (V v).valuation.Completion)) * (j v).inv)
    (hdet_F : (∀ i j0, i ∈ O_orb → j0 ∉ O_orb → y i j0 = 0) →
      ∃ c : F, algebraMap F (AlgebraicClosure F) c =
        (y.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det) :
    letI : Algebra (ZMod p) F :=
      ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
    letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
    let hkF := isGlobalFunctionField_constSubfield p F
    ∑ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v},
      ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χv v (b v)).val = 0 := by
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  letI : ∀ v : P, CharP (E v) p := hchar_E
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
  let hkF := isGlobalFunctionField_constSubfield p F
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  haveI : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
  have hy_eq : ∀ v : P, (j v).inv * (b v).val.val * (j v).val = Matrix.of fun a c => incR v (y a c) :=
    fun v => by
      rw [hb v]
      calc (j v).inv * ((j v).val * (Matrix.of fun a c => incR v (y a c)) * (j v).inv) * (j v).val
          = ((j v).inv * (j v).val) * (Matrix.of fun a c => incR v (y a c)) * ((j v).inv * (j v).val) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.of fun a c => incR v (y a c) := by rw [(j v).inv_val, Matrix.one_mul, Matrix.mul_one]
  have hy_blk : ∀ i j0, i ∈ O_orb → j0 ∉ O_orb → y i j0 = 0 := fun i j0 hi hj0 => by
    obtain ⟨v0⟩ := nonempty_place hkF
    let vP0 : P := (placeEquiv hkF).symm v0
    have h0 : ((j vP0)⁻¹ * (b vP0).val * j vP0).val i j0 = 0 :=
      hblock_R ((j vP0)⁻¹ * (b vP0).val * j vP0)
        ((eqsSubgroup p n hS (E vP0)).mul_mem
          ((eqsSubgroup p n hS (E vP0)).mul_mem
            ((eqsSubgroup p n hS (E vP0)).inv_mem (hj vP0)) (hH_eqs vP0 (b vP0).val (b vP0).property)) (hj vP0))
        i j0 (by simp [hi, hj0])
    change ((j vP0).inv * (b vP0).val.val * (j vP0).val) i j0 = 0 at h0
    rw [hy_eq vP0] at h0; exact (map_eq_zero (incR vP0)).mp h0
  obtain ⟨c, hc⟩ := hdet_F hy_blk
  have hdet_eq : ∀ v : P, (χv v (b v)).val = incR v (algebraMap F B c) := fun v => by
    rw [hc]
    have hdet_j : ((j v).inv.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det *
        ((j v).val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det = 1 := by
      let M1 : Matrix O_orb O_orb (E v) := (j v)⁻¹.val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val
      let M2 : Matrix O_orb O_orb (E v) := (j v).val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val
      have hmul_sub : M1 * M2 = ((j v)⁻¹.val * (j v).val).submatrix (Subtype.val : O_orb → Fin n) Subtype.val :=
        (block_submatrix_mul O_orb
          (fun i0 j0 hi0 hj0 => hblock_R (j v)⁻¹ ((eqsSubgroup p n hS (E v)).inv_mem (hj v)) i0 j0 (by simp [hi0, hj0]))).symm
      change M1.det * M2.det = 1
      rw [← Matrix.det_mul, hmul_sub, show (j v)⁻¹.val * (j v).val = 1 from (j v).inv_val]
      change ((1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det = 1
      rw [show (1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb → Fin n) Subtype.val = 1 by
        ext ⟨a, _⟩ ⟨b0, _⟩; simp [Matrix.one_apply]]
      exact Matrix.det_one
    have h1 : (((j v)⁻¹ * (b v).val * j v).val.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det =
        (χv v (b v)).val := by
      rw [hdet_mul ((j v)⁻¹ * (b v).val) (j v)
          ((eqsSubgroup p n hS (E v)).mul_mem ((eqsSubgroup p n hS (E v)).inv_mem (hj v))
            (hH_eqs v (b v).val (b v).property)),
        hdet_mul (j v)⁻¹ (b v).val ((eqsSubgroup p n hS (E v)).inv_mem (hj v))]
      have hinv_eq : (j v)⁻¹.val = (j v).inv := rfl
      rw [hinv_eq, mul_right_comm, hdet_j, one_mul, hχ_val]
    rw [← h1]
    change (((j v).inv * (b v).val.val * (j v).val).submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det =
      incR v (y.submatrix (Subtype.val : O_orb → Fin n) Subtype.val).det
    rw [hy_eq v, RingHom.map_det]
    congr 1
  have hc_ne : c ≠ 0 := fun hc0 => by
    obtain ⟨v0⟩ := nonempty_place hkF
    let vP0 : P := (placeEquiv hkF).symm v0
    have h : (χv vP0 (b vP0)).val = incR vP0 (algebraMap F B c) := hdet_eq vP0
    rw [hc0, map_zero, map_zero] at h
    exact (χv vP0 (b vP0)).ne_zero h
  let cU : Fˣ := Units.mk0 c hc_ne
  have hprinc := degree_principal hkF cU
  rw [Liuxiv.FunctionFieldIdeleDegree.degree_eq_sum] at hprinc
  have hterm : ∀ v : P, valOrdAt (γ v) (χv v (b v)).val =
      ordAt hkF (placeEquiv hkF v) (ideleGroupEquiv (constSubfield p F) F (diagonalUnitsEmbedding hkF cU) (placeEquiv hkF v)) := fun v => by
    have : IsDiscreteValuationRing v.val := v.property
    have hv_eq : Valued.v (χv v (b v)).val = γ v ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation cU := by
      rw [hdet_eq v]; exact hval_F v cU
    have hord := ordAt_eq_ord hkF v cU
    dsimp only at hord
    exact (valOrdAt_spec (hγ_bd v).1 (hγ_bd v).2 hv_eq).trans hord.symm
  simp_rw [hterm]
  let suppP : Finset P := (divisor hkF (diagonalUnitsEmbedding hkF cU)).support.map (placeEquiv hkF).symm.toEmbedding
  rw [finsum_eq_sum_of_support_subset _ (s := suppP) (fun v hv => by
    rw [Finset.mem_coe, Finset.mem_map_equiv, Equiv.symm_symm, Finsupp.mem_support_iff]
    intro h0; apply hv; change ((placeEquiv hkF v).degree : ℤ) * ordAt hkF (placeEquiv hkF v) _ = 0
    rw [show ordAt hkF (placeEquiv hkF v) (ideleGroupEquiv (constSubfield p F) F (diagonalUnitsEmbedding hkF cU) (placeEquiv hkF v)) = 0 from h0, mul_zero])]
  have hsum_eq : ∑ v ∈ suppP, ((placeEquiv hkF v).degree : ℤ) *
      ordAt hkF (placeEquiv hkF v) (ideleGroupEquiv (constSubfield p F) F (diagonalUnitsEmbedding hkF cU) (placeEquiv hkF v)) =
    ∑ vP ∈ (divisor hkF (diagonalUnitsEmbedding hkF cU)).support,
      (vP.degree : ℤ) * ordAt hkF vP (ideleGroupEquiv (constSubfield p F) F (diagonalUnitsEmbedding hkF cU) vP) := by
    let fP : GlobalFunctionFieldPlace (constSubfield p F) F → ℤ := fun vP =>
      (vP.degree : ℤ) * ordAt hkF vP (ideleGroupEquiv (constSubfield p F) F (diagonalUnitsEmbedding hkF cU) vP)
    change ∑ v ∈ (divisor hkF (diagonalUnitsEmbedding hkF cU)).support.map (placeEquiv hkF).symm.toEmbedding,
      fP (placeEquiv hkF v) = ∑ vP ∈ (divisor hkF (diagonalUnitsEmbedding hkF cU)).support, fP vP
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun vP _ => congrArg fP ((placeEquiv hkF).apply_symm_apply vP)
  exact hsum_eq.trans hprinc

/-- Build the `σ(Γ)`-orbit block-determinant characters `χ α v : H v →* (E v)ˣ` and the global
degree homomorphism `degFull : A →* Multiplicative (Fin s → ℤ)`. -/
lemma orbit_degFull (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hcomap : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH : let inc := fun v (x : AlgebraicClosure F) =>
            (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
          let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
            (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
            (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
          let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
            ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
          ∀ v g, g ∈ H v ↔
            (∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
            (j v).inv * g.val * (j v).val ∈ lc v)
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
    let orb : Fin n → Finset (Fin n) := fun i =>
      open Classical in
      Finset.univ.filter fun j => ∃ g : Γ, w (σ g i) - w j ∈ qSat D
    let S_orb : Finset (Finset (Fin n)) := Finset.univ.image orb
    letI : Algebra (ZMod p) F :=
      ((algebraMap (RatFunc (ZMod p)) F).comp
        (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
    letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
    let hkF := isGlobalFunctionField_constSubfield p F
    ∃ (s : ℕ) (O_orb : Fin s → Finset (Fin n))
      (χ : ∀ (α : Fin s) (v : P), H v →* (E v)ˣ)
      (γ : ∀ v : P, (V v).ValueGroup)
      (degFull : A →* Multiplicative (Fin s → ℤ)),
      (∀ α, O_orb α ∈ S_orb) ∧
      (∀ O' ∈ S_orb, ∃ α, O_orb α = O') ∧
      (∀ α (g : Γ) i, σ g i ∈ O_orb α ↔ i ∈ O_orb α) ∧
      (∀ α, (O_orb α).Nonempty) ∧
      (∀ v, 0 < γ v ∧ γ v < 1) ∧
      (∀ v (y : Fˣ), Valued.v (inc v (algebraMap F B y.val)) =
        haveI := v.property
        γ v ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) ∧
      (∀ α (v : P) (g : H v), (χ α v g).val =
        (g.val.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det) ∧
      (∀ α (v : P) (g : H v), ∃ m : ℤ, Valued.v (χ α v g).val = γ v ^ m) ∧
      (∀ α (v : P) (t : Fin r → (E v)ˣ) (h : H v), h.val.val = TcV.T w t →
        χ α v h = ∏ i ∈ O_orb α, TcV.ev t (w i)) ∧
      (∀ (x : A) (α : Fin s), Multiplicative.toAdd (degFull x) α =
        ∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val) ∧
      (∀ (x : A), (∀ v, x v ∈ K v) → degFull x = 1) ∧
      (∀ b : A, rat b → degFull b = 1) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
  let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  haveI : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
  haveI : Infinite (RatFunc (ZMod p)) := Infinite.of_injective (fun k : ℕ => (RatFunc.X : RatFunc (ZMod p)) ^ k)
    fun k1 k2 h => by
      have hp : (Polynomial.X : Polynomial (ZMod p)) ^ k1 = Polynomial.X ^ k2 :=
        IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)) (by simpa [RatFunc.algebraMap_X] using h)
      simpa using congrArg Polynomial.natDegree hp
  haveI : Infinite B := Infinite.of_injective (algebraMap (RatFunc (ZMod p)) B)
    (algebraMap (RatFunc (ZMod p)) B).injective
  haveI : ∀ v : P, CharP (E v) p := fun v =>
    let f : F →+* E v :=
      (UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom).comp
        (algebraMap F B)
    letI : Algebra F (E v) := f.toAlgebra
    charP_of_injective_algebraMap
      ((UniformSpace.Completion.coe_injective (WithVal (V v).valuation)).comp
        ((WithVal.equiv (V v).valuation).symm.injective.comp (algebraMap F B).injective)) p
  letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
  let hkF := isGlobalFunctionField_constSubfield p F
  let orb : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => ∃ g : Γ, w (σ g i) - w j ∈ qSat D
  let S_orb : Finset (Finset (Fin n)) := Finset.univ.image orb
  let s : ℕ := S_orb.card
  let eO : Fin s ≃ S_orb := S_orb.equivFin.symm
  let O_orb : Fin s → Finset (Fin n) := fun α => (eO α).val
  have hO_inv : ∀ α (g : Γ) i, σ g i ∈ O_orb α ↔ i ∈ O_orb α := fun α g i => by
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (eO α).property
    have hmem : ∀ a, a ∈ O_orb α ↔ ∃ h : Γ, w (σ h i0) - w a ∈ qSat D := fun a => by
      dsimp [O_orb]; rw [← hi0]; simp [orb]
    rw [hmem, hmem]; constructor
    · rintro ⟨h, hh⟩; refine ⟨g⁻¹ * h, ?_⟩
      simpa [map_mul, Equiv.Perm.mul_apply, show σ g⁻¹ (σ g i) = i by simp] using
        sigma_preserves_qSat p n r F hS hmd σ hσ_G g⁻¹ hh
    · rintro ⟨h, hh⟩; refine ⟨g * h, ?_⟩
      simpa [map_mul, Equiv.Perm.mul_apply] using
        sigma_preserves_qSat p n r F hS hmd σ hσ_G g hh
  have hO_qsat : ∀ α i j, i ∈ O_orb α → j ∉ O_orb α → w i - w j ∉ qSat D := fun α i j hi hj hq => by
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (eO α).property
    have hmem : ∀ a, a ∈ O_orb α ↔ ∃ h : Γ, w (σ h i0) - w a ∈ qSat D := fun a => by
      dsimp [O_orb]; rw [← hi0]; simp [orb]
    obtain ⟨h, hh⟩ := (hmem i).mp hi
    exact hj ((hmem j).mpr ⟨h, by simpa [sub_add_sub_cancel] using (qSat D).add_mem hh hq⟩)
  have hO_ne : ∀ α, (O_orb α).Nonempty := fun α => by
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (eO α).property
    exact ⟨i0, by dsimp [O_orb]; rw [← hi0]; simp [orb]; exact ⟨1, by simp⟩⟩
  have hblock_R : ∀ (α : Fin s) {R : Type} [Field R] [CharP R p]
      (u : (Matrix (Fin n) (Fin n) R)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom R) (cdMat u.val u.inv) q = 0) →
      ∀ i j, ¬ (i ∈ O_orb α ↔ j ∈ O_orb α) → u.val i j = 0 := fun α _ _ _ u hu i j hne => by
    by_cases hi : i ∈ O_orb α
    · exact entry_zero_of_not_qSat p n r hS hmd (hO_qsat α i j hi fun hj => hne (iff_of_true hi hj)) hu
    · have hj : j ∈ O_orb α := by by_contra h; exact hne (iff_of_false hi h)
      let β := eO.symm ⟨orb i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      have hβ : O_orb β = orb i := by simp [O_orb, β]
      have hiβ : i ∈ O_orb β := by rw [hβ]; simp [orb]; exact ⟨1, by simp⟩
      have hjβ : j ∉ O_orb β := fun hm => by
        rw [hβ] at hm; simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        obtain ⟨g2, hg2⟩ := hm
        have : σ g2 i ∈ O_orb α := by
          by_contra hni; exact hO_qsat α j (σ g2 i) hj hni (by simpa using (qSat D).neg_mem hg2)
        exact hi ((hO_inv α g2 i).mp this)
      exact entry_zero_of_not_qSat p n r hS hmd (hO_qsat β i j hiβ hjβ) hu
  have hdet_mul : ∀ (α : Fin s) {R : Type} [Field R] [CharP R p]
      (u1 u2 : (Matrix (Fin n) (Fin n) R)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom R) (cdMat u1.val u1.inv) q = 0) →
      ((u1 * u2).val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det =
      (u1.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det *
      (u2.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det := fun α _ _ _ u1 u2 hu1 => by
    change ((u1.val * u2.val).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = _
    rw [block_submatrix_mul (O_orb α) fun i j hi hj => hblock_R α u1 hu1 i j (by simp [hi, hj]),
      Matrix.det_mul]
  let χ : ∀ (α : Fin s) (v : P), H v →* (E v)ˣ := fun α v =>
    { toFun := fun g =>
        ⟨(g.val.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det,
         (g.val.inv.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det,
         by have h := hdet_mul α g.val g.val⁻¹ ((hH v g.val).mp g.property).1
            rw [mul_inv_cancel] at h
            refine h.symm.trans ?_
            change ((1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1
            rw [show (1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val = 1 by
              ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]]
            exact Matrix.det_one,
         by have h := hdet_mul α g.val⁻¹ g.val
              ((eqsSubgroup p n hS (E v)).inv_mem ((hH v g.val).mp g.property).1)
            rw [inv_mul_cancel] at h
            refine h.symm.trans ?_
            change ((1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1
            rw [show (1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val = 1 by
              ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]]
            exact Matrix.det_one⟩
      map_one' := Units.ext (by
        change ((1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1
        rw [show (1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val = 1 by
          ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]]
        exact Matrix.det_one)
      map_mul' := fun g1 g2 => Units.ext (hdet_mul α g1.val g2.val ((hH v g1.val).mp g1.property).1) }
  have hπ_ex : ∀ v : P, ∃ πv : Fˣ,
      haveI := v.property; Liuxiv.DiscreteValuationOrder.ord v.val.valuation πv = 1 :=
    fun v => by haveI := v.property; exact Liuxiv.DiscreteValuationOrder.exists_order_one v.val.valuation
  choose πF hπF using hπ_ex
  let γ : ∀ v : P, (V v).ValueGroup := fun v => Valued.v (inc v (algebraMap F B (πF v).val))
  have hinc_v : ∀ (v : P) (b : B), Valued.v (inc v b) = (V v).valuation b := fun v b =>
    Valued.valuedCompletion_apply (WithVal.toVal (V v).valuation b)
  have hγ_bd : ∀ v : P, 0 < γ v ∧ γ v < 1 := fun v => by
    letI := v.property
    have hγ_eq : γ v = (V v).valuation (algebraMap F B (πF v).val) := hinc_v v _
    refine ⟨by rw [hγ_eq, zero_lt_iff, ne_eq, Valuation.zero_iff]
               exact (map_ne_zero _).mpr (πF v).ne_zero, ?_⟩
    have hlt := (Liuxiv.DiscreteValuationOrder.ord_pos_iff v.val.valuation (πF v)).mp (by rw [hπF v]; omega)
    rw [hγ_eq]
    have hle : (V v).valuation (algebraMap F B (πF v).val) ≤ 1 :=
      ((V v).valuation_le_one_iff _).mpr (by
        change (πF v).val ∈ (V v).comap (algebraMap F B); rw [hcomap v]
        exact (v.val.valuation_le_one_iff _).mp hlt.le)
    refine lt_of_le_of_ne hle fun he => hlt.not_ge ?_
    have hinv : v.val.valuation (πF v).val⁻¹ ≤ 1 := (v.val.valuation_le_one_iff _).mpr (by
      rw [← hcomap v]; change algebraMap F B (πF v).val⁻¹ ∈ V v
      rw [← (V v).valuation_le_one_iff, map_inv₀, map_inv₀, he, inv_one])
    rw [map_inv₀] at hinv
    exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (πF v).ne_zero))).mp hinv
  have hval_F : ∀ (v : P) (y : Fˣ), Valued.v (inc v (algebraMap F B y.val)) =
      haveI := v.property; γ v ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation y := fun v y => by
    haveI := v.property
    have hγ_eq : γ v = (V v).valuation (algebraMap F B (πF v).val) := hinc_v v _
    rw [hinc_v v, hγ_eq]
    exact val_alg_eq_zpow v.val (V v) (hcomap v) (πF v) (hπF v) y
  have hdet_ds_F : ∀ (α : Fin s) (y : Matrix (Fin n) (Fin n) B),
      (∀ i j, IsSeparable F (y i j)) → (∀ g : Γ, tw g y = y) →
      (∀ i j, i ∈ O_orb α → j ∉ O_orb α → y i j = 0) →
      ∃ c : F, algebraMap F B c =
        (y.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det := fun α y hsep hfix hy_blk => by
    let detY : B := (y.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det
    have hsc : ∀ (τ : Equiv.Perm (O_orb α)),
        ((Equiv.Perm.sign τ : ℤ) : B) ∈ separableClosure F B := fun τ => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
      · simpa [h] using (separableClosure F B).one_mem
      · simpa [h] using (separableClosure F B).neg_mem (separableClosure F B).one_mem
    have hdet_sep : IsSeparable F detY := by
      have hmem : detY ∈ separableClosure F B := by
        rw [show detY = ∑ τ : Equiv.Perm (O_orb α),
            ((Equiv.Perm.sign τ : ℤ) : B) * ∏ i : O_orb α, y (τ i).val i.val by
          simp [detY, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
        exact Subfield.sum_mem (separableClosure F B).toSubfield fun τ _ =>
          Subfield.mul_mem _ (hsc τ)
            (Subfield.prod_mem _ fun i _ => mem_separableClosure_iff.mpr (hsep _ _))
      exact mem_separableClosure_iff.mp hmem
    have hdet_fix : ∀ g : Γ, g detY = detY := fun g => by
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B =>
        (M.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det) (hfix g)
      change (((d g).val.val * (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j)))) * (d g).val.inv |>.submatrix _ _).det = detY at h1
      have hdg_blk : ∀ i j, i ∈ O_orb α → j ∉ O_orb α → (d g).val.val i j = 0 := fun i j hi hj =>
        hblock_R α (d g).val ((hS _).mp (d g).property) i j (by simp [hi, hj])
      have hy_tw_blk : ∀ i j, i ∈ O_orb α → j ∉ O_orb α →
          (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))) i j = 0 := fun i j hi hj => by
        change g (y (σ g⁻¹ i) (σ g⁻¹ j)) = 0
        rw [hy_blk _ _ ((hO_inv α g⁻¹ i).mpr hi) (fun hm => hj ((hO_inv α g⁻¹ j).mp hm)), map_zero]
      have hM_blk : ∀ i j, i ∈ O_orb α → j ∉ O_orb α →
          ((d g).val.val * (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b)))) i j = 0 := fun i j hi hj => by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ O_orb α
        · rw [hy_tw_blk k j hk hj, mul_zero]
        · rw [hdg_blk i k hi hk, zero_mul]
      rw [block_submatrix_mul (O_orb α) hM_blk, block_submatrix_mul (O_orb α) hdg_blk,
        Matrix.det_mul, Matrix.det_mul] at h1
      have hcan : ((d g).val.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det *
          ((d g).val.inv.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1 := by
        rw [← Matrix.det_mul, ← block_submatrix_mul (O_orb α) hdg_blk, (d g).val.val_inv]
        change ((1 : Matrix (Fin n) (Fin n) B).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1
        rw [show (1 : Matrix (Fin n) (Fin n) B).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val = 1 by
          ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]]
        exact Matrix.det_one
      rw [show _ * _ * _ = (((d g).val.val.submatrix Subtype.val Subtype.val).det *
          ((d g).val.inv.submatrix Subtype.val Subtype.val).det) *
          ((Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))).submatrix Subtype.val Subtype.val).det by ring,
        hcan, one_mul] at h1
      have hperm := blockDet_perm_conj (O_orb α) (σ g) (hO_inv α g) (y.map g.toRingHom)
      have hmap_det : ((y.map g.toRingHom).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = g detY := by
        rw [show g detY = g.toRingHom (y.submatrix Subtype.val Subtype.val).det from rfl, RingHom.map_det]
        rfl
      have hof : (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) =
          Matrix.of fun i j => (y.map g.toRingHom) ((σ g)⁻¹ i) ((σ g)⁻¹ j) := by
        ext i j; simp [map_inv]
      rw [hof, hperm, hmap_det] at h1; exact h1
    let Lx : IntermediateField F B := IntermediateField.normalClosure F (IntermediateField.adjoin F {detY}) B
    haveI : FiniteDimensional F Lx := inferInstance
    haveI : Normal F Lx := inferInstance
    haveI : Algebra.IsSeparable F Lx := by
      have hle : Lx ≤ separableClosure F B := by
        dsimp only [Lx, IntermediateField.normalClosure]
        refine iSup_le fun f => ?_; rintro _ ⟨u, rfl⟩
        have hsub : IntermediateField.adjoin F {detY} ≤ separableClosure F B :=
          IntermediateField.adjoin_le_iff.mpr fun a ha => by
            rw [Set.mem_singleton_iff.mp ha]; exact mem_separableClosure_iff.mpr hdet_sep
        have hu_sep : (minpoly F u.val).Separable := mem_separableClosure_iff.mp (hsub u.property)
        have hmp : minpoly F (f u) = minpoly F u.val :=
          (minpoly.algHom_eq f f.injective u).trans
            (minpoly.algHom_eq _ (IntermediateField.adjoin F {detY}).val.injective u).symm
        exact mem_separableClosure_iff.mpr (by change (minpoly F (f u)).Separable; rwa [hmp])
      exact ⟨fun u => by
        have := mem_separableClosure_iff.mp (hle u.property)
        change (minpoly F u).Separable
        rwa [← minpoly.algHom_eq Lx.val Lx.val.injective u]⟩
    haveI : IsGalois F Lx := IsGalois.mk
    have hxLx : detY ∈ Lx := (IntermediateField.le_normalClosure _) (IntermediateField.subset_adjoin F {detY} rfl)
    have hmem : (⟨detY, hxLx⟩ : Lx) ∈ IntermediateField.fixedField (⊤ : Subgroup (Lx ≃ₐ[F] Lx)) := by
      intro ⟨gL, _⟩
      exact Subtype.ext ((AlgEquiv.liftNormal_commutes gL B ⟨detY, hxLx⟩).symm.trans
        (hdet_fix (AlgEquiv.liftNormal gL B)))
    rw [IsGalois.fixedField_top] at hmem
    obtain ⟨c, hc⟩ := hmem; exact ⟨c, congrArg Subtype.val hc⟩
  have hχ_val_zpow : ∀ (α : Fin s) (v : P) (g : H v),
      ∃ m : ℤ, Valued.v (χ α v g).val = γ v ^ m := fun α v g => by
    let g0 : (Matrix (Fin n) (Fin n) (E v))ˣ := (j v)⁻¹ * g.val * j v
    have hg0_eqs : ∀ q ∈ S, eval₂ (Int.castRingHom (E v)) (cdMat g0.val g0.inv) q = 0 :=
      (eqsSubgroup p n hS (E v)).mul_mem
        ((eqsSubgroup p n hS (E v)).mul_mem
          ((eqsSubgroup p n hS (E v)).inv_mem (hj v)) ((hH v g.val).mp g.property).1) (hj v)
    have hg0_lc := ((hH v g.val).mp g.property).2
    have hχ_eq : (χ α v g).val =
        (g0.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det := by
      have hj_eq := hj v
      have hdet_j : ((j v).inv.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det *
          ((j v).val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1 := by
        let M1 : Matrix (O_orb α) (O_orb α) (E v) :=
          (j v)⁻¹.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val
        let M2 : Matrix (O_orb α) (O_orb α) (E v) :=
          (j v).val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val
        have hmul_sub : M1 * M2 =
            ((j v)⁻¹.val * (j v).val).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val :=
          (block_submatrix_mul (O_orb α)
            (fun i0 j0 hi0 hj0 => hblock_R α (j v)⁻¹ ((eqsSubgroup p n hS (E v)).inv_mem hj_eq) i0 j0 (by simp [hi0, hj0]))).symm
        change M1.det * M2.det = 1
        rw [← Matrix.det_mul, hmul_sub, show (j v)⁻¹.val * (j v).val = 1 from (j v).inv_val]
        change ((1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det = 1
        rw [show (1 : Matrix (Fin n) (Fin n) (E v)).submatrix (Subtype.val : O_orb α → Fin n) Subtype.val = 1 by
          ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]]
        exact Matrix.det_one
      have h1 : (g0.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det =
          ((j v).inv.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det *
          (g.val.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det *
          ((j v).val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det := by
        change (((j v)⁻¹ * g.val * j v).val.submatrix _ _).det = _
        rw [hdet_mul α ((j v)⁻¹ * g.val) (j v)
            ((eqsSubgroup p n hS (E v)).mul_mem ((eqsSubgroup p n hS (E v)).inv_mem hj_eq)
              ((hH v g.val).mp g.property).1),
          hdet_mul α (j v)⁻¹ g.val ((eqsSubgroup p n hS (E v)).inv_mem hj_eq)]
        rfl
      rw [h1, show _ * _ * _ = (((j v).inv.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det *
          ((j v).val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det) *
          (g.val.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det by ring, hdet_j, one_mul]
      rfl
    rw [hχ_eq]
    let proj : Matrix (Fin n) (Fin n) (E v) → E v := fun M =>
      (M.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det
    let S_rat : Set (Matrix (Fin n) (Fin n) (E v)) :=
      {a | ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g1, tw g1 y = y) ∧ ∀ i j, a i j = inc v (y i j)}
    let S_blk : Set (Matrix (Fin n) (Fin n) (E v)) :=
      {a | ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g1, tw g1 y = y) ∧
        (∀ i j, i ∈ O_orb α → j ∉ O_orb α → y i j = 0) ∧
        ∀ i j, a i j = inc v (y i j)}
    let trunc : Matrix (Fin n) (Fin n) (E v) → Matrix (Fin n) (Fin n) (E v) :=
      fun M => Matrix.of fun i j => if (i ∈ O_orb α ↔ j ∈ O_orb α) then M i j else 0
    have htrunc_cont : Continuous trunc :=
      continuous_pi fun i => continuous_pi fun j0 => by
        by_cases h : (i ∈ O_orb α ↔ j0 ∈ O_orb α)
        · have hc : Continuous fun M : Matrix (Fin n) (Fin n) (E v) => M i j0 :=
            (continuous_apply j0).comp (continuous_apply i)
          simpa [trunc, h] using hc
        · simpa [trunc, h] using continuous_const
    have htrunc_g0 : trunc g0.val = g0.val := by
      ext i j0; simp only [trunc, Matrix.of_apply]
      by_cases h : (i ∈ O_orb α ↔ j0 ∈ O_orb α)
      · simp [h]
      · simp [h, hblock_R α g0 hg0_eqs i j0 h]
    have htrunc_maps : trunc '' S_rat ⊆ S_blk := by
      rintro _ ⟨a, ⟨y, hsep, hfix, ha⟩, rfl⟩
      let y' : Matrix (Fin n) (Fin n) B :=
        Matrix.of fun i j0 => if (i ∈ O_orb α ↔ j0 ∈ O_orb α) then y i j0 else 0
      refine ⟨y', fun i j0 => by
          dsimp [y']; split_ifs
          · exact hsep i j0
          · exact mem_separableClosure_iff.mp (separableClosure F B).zero_mem,
        fun g1 => ?_, fun i j0 hi hj0 => by simp [y', hi, hj0],
        fun i j0 => by
          dsimp only [trunc, y', Matrix.of_apply]
          by_cases h1 : i ∈ O_orb α ↔ j0 ∈ O_orb α
          · rw [if_pos h1, if_pos h1]; exact ha i j0
          · rw [if_neg h1, if_neg h1]; exact (map_zero (UniformSpace.Completion.coeRingHom.comp
              (WithVal.equiv (V v).valuation).symm.toRingHom)).symm⟩
      ext i j0
      have hd_inv : ∀ a b, ¬ (a ∈ O_orb α ↔ b ∈ O_orb α) → (d g1).val.inv a b = 0 := fun a b hab =>
        hblock_R α (d g1).val⁻¹ ((hS _).mp (G.inv_mem (d g1).property)) a b hab
      have hLHS : tw g1 y' i j0 = if (i ∈ O_orb α ↔ j0 ∈ O_orb α) then tw g1 y i j0 else 0 := by
        simp only [tw, Matrix.mul_apply, Matrix.of_apply]
        by_cases hij : i ∈ O_orb α ↔ j0 ∈ O_orb α
        · simp only [hij, ite_true]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkj : k ∈ O_orb α ↔ j0 ∈ O_orb α
          · congr 1; refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hil : i ∈ O_orb α ↔ l ∈ O_orb α
            · have hlk : l ∈ O_orb α ↔ k ∈ O_orb α := hil.symm.trans (hij.trans hkj.symm)
              have hσ_lk : σ g1⁻¹ l ∈ O_orb α ↔ σ g1⁻¹ k ∈ O_orb α := by
                rwa [hO_inv α g1⁻¹ l, hO_inv α g1⁻¹ k]
              simp only [y', Matrix.of_apply, if_pos hσ_lk]
            · rw [hblock_R α (d g1).val ((hS _).mp (d g1).property) i l hil, zero_mul, zero_mul]
          · rw [hd_inv k j0 hkj, mul_zero, mul_zero]
        · simp only [hij, ite_false]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hkj : k ∈ O_orb α ↔ j0 ∈ O_orb α
          · have hik : ¬ (i ∈ O_orb α ↔ k ∈ O_orb α) := fun h => hij (h.trans hkj)
            rw [Finset.sum_eq_zero fun l _ => by
              by_cases hil : i ∈ O_orb α ↔ l ∈ O_orb α
              · have hlk : ¬ (l ∈ O_orb α ↔ k ∈ O_orb α) := fun h => hik (hil.trans h)
                have hσ_lk : ¬ (σ g1⁻¹ l ∈ O_orb α ↔ σ g1⁻¹ k ∈ O_orb α) := by
                  rwa [hO_inv α g1⁻¹ l, hO_inv α g1⁻¹ k]
                simp only [y', Matrix.of_apply, if_neg hσ_lk, map_zero, mul_zero]
              · rw [hblock_R α (d g1).val ((hS _).mp (d g1).property) i l hil, zero_mul], zero_mul]
          · rw [hd_inv k j0 hkj, mul_zero]
      rw [hLHS]; dsimp [y']; split_ifs
      · exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j0) (hfix g1)
      · rfl
    have hmem_blk : g0.val ∈ closure S_blk := by
      rw [← htrunc_g0]
      exact (closure_mono htrunc_maps) (image_closure_subset_closure_image htrunc_cont ⟨g0.val, hg0_lc, rfl⟩)
    have hproj_cont : Continuous proj := by
      have heq : proj = fun M : Matrix (Fin n) (Fin n) (E v) =>
          ∑ τ : Equiv.Perm (O_orb α), ((Equiv.Perm.sign τ : ℤ) : E v) * ∏ i : O_orb α, M (τ i).val i.val :=
        funext fun M => by simp [proj, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact cont_finset_sum _ _ fun τ _ =>
        continuous_const.mul (cont_finset_prod _ _ fun i _ =>
          (continuous_apply i.val).comp (continuous_apply (τ i).val))
    have hmem_E : proj g0.val ∈ closure (proj '' S_blk) :=
      image_closure_subset_closure_image hproj_cont ⟨g0.val, hmem_blk, rfl⟩
    have hS_val : ∀ z ∈ proj '' S_blk, z = 0 ∨ ∃ m : ℤ, Valued.v z = γ v ^ m := by
      rintro _ ⟨a, ⟨y, hsep, hfix, hy_b1, ha⟩, rfl⟩
      obtain ⟨c, hc⟩ := hdet_ds_F α y hsep hfix hy_b1
      let incR : B →+* E v :=
        UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
      have hz_eq : proj a = inc v (algebraMap F B c) := by
        rw [hc]
        change (a.submatrix _ _).det = incR (y.submatrix _ _).det
        rw [RingHom.map_det]
        congr 1; ext i1 i2; exact ha i1.val i2.val
      by_cases hc0 : c = 0
      · left; rw [hz_eq, hc0, map_zero]; exact map_zero incR
      · right; exact ⟨_, by rw [hz_eq]; exact hval_F v (Units.mk0 c hc0)⟩
    exact val_in_zpowers_of_mem_closure (hγ_bd v).1 hS_val hmem_E (by rw [← hχ_eq]; exact (χ α v g).ne_zero)
  have hdet_le_unit : ∀ (α : Fin s) (v : P) (u : Matrix (Fin n) (Fin n) (E v)),
      (∀ a b, Valued.v (u a b) ≤ 1) →
      Valued.v (u.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det ≤ 1 := fun α v u hu => by
    rw [Matrix.det_apply]
    refine val_sum_le_one _ _ _ fun τ _ => ?_
    have h1 : Valued.v ((Equiv.Perm.sign τ : ℤ) : E v) ≤ 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have h2 : Valued.v (∏ i : O_orb α, u (τ i).val i.val) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one' fun i _ => hu _ _
    simpa [Units.smul_def, zsmul_eq_mul, map_mul] using mul_le_mul' h1 h2
  have hfin_supp : ∀ (x : A) (α : Fin s),
      (Function.support fun v : P =>
        ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val).Finite := fun x α =>
    (Filter.eventually_cofinite.mp x.property).subset fun v hv hmem => hv <| by
      have hle := hdet_le_unit α v (x v).val.val fun a b => ((hK v (x v)).mp hmem a b).1
      have hge := hdet_le_unit α v (x v).val.inv fun a b => ((hK v (x v)).mp hmem a b).2
      have hv1 : Valued.v (χ α v (x v)).val = 1 := le_antisymm hle (by
        have hinv : (Valued.v (χ α v (x v)).val)⁻¹ ≤ 1 := by
          rw [← map_inv₀, ← Units.val_inv_eq_inv_val]; exact hge
        exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (χ α v (x v)).ne_zero))).mp hinv)
      simp [valOrdAt_eq_zero_of_one (hγ_bd v).1 (hγ_bd v).2 hv1]
  let degFull : A →* Multiplicative (Fin s → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd fun α =>
        ∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val
      map_one' := by
        ext α
        change (∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v ((1 : A) v)).val) = 0
        refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
        rw [show (1 : A) v = 1 from rfl, map_one, Units.val_one,
          valOrdAt_eq_zero_of_one (hγ_bd v).1 (hγ_bd v).2 (map_one _), mul_zero]
      map_mul' := fun x y => by
        ext α
        change (∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v * y v)).val) =
          (∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val) +
          (∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (y v)).val)
        simp_rw [map_mul, Units.val_mul,
          valOrdAt_mul (hγ_bd _).1 (hγ_bd _).2 (hχ_val_zpow α _ (x _)) (hχ_val_zpow α _ (y _)), mul_add]
        exact finsum_add_distrib (hfin_supp x α) (hfin_supp y α) }
  have hdeg_K : ∀ x : A, (∀ v, x v ∈ K v) → degFull x = 1 := fun x hx => by
    ext α
    change (∑ᶠ v : P, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val) = 0
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have hle := hdet_le_unit α v (x v).val.val fun a b => ((hK v (x v)).mp (hx v) a b).1
    have hge := hdet_le_unit α v (x v).val.inv fun a b => ((hK v (x v)).mp (hx v) a b).2
    have hv1 : Valued.v (χ α v (x v)).val = 1 := le_antisymm hle (by
      have hinv : (Valued.v (χ α v (x v)).val)⁻¹ ≤ 1 := by
        rw [← map_inv₀, ← Units.val_inv_eq_inv_val]; exact hge
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (χ α v (x v)).ne_zero))).mp hinv)
    simp [valOrdAt_eq_zero_of_one (hγ_bd v).1 (hγ_bd v).2 hv1]
  have hdeg_rat : ∀ b : A, (∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (b v).val.val = (j v).val * (Matrix.of fun a c => inc v (y a c)) * (j v).inv) →
      degFull b = 1 := by
    rintro b ⟨y, hsep, hfix, hb⟩
    ext α
    exact finsum_degree_eq_zero_of_det_eq (w := w) (D := D) V hS j H K hj
      (fun v g hg => ((hH v g).mp hg).1) (O_orb α) (hblock_R α) (hdet_mul α)
      inferInstance (χ α) (fun _ _ => rfl) γ hγ_bd hval_F b y hb (hdet_ds_F α y hsep hfix)
  refine ⟨s, O_orb, χ, γ, degFull, fun α => (eO α).property,
    fun O' hO' => ⟨eO.symm ⟨O', hO'⟩, by simp [O_orb]⟩, hO_inv, hO_ne, hγ_bd, hval_F,
    fun _ _ _ => rfl, hχ_val_zpow,
    fun α v t h hh => Units.ext (by
      change (h.val.val.submatrix (Subtype.val : O_orb α → Fin n) Subtype.val).det =
        (∏ i ∈ O_orb α, TcV.ev t (w i)).val
      rw [hh, TcV.T, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
      simp only [Function.comp_apply]
      exact (Finset.prod_coe_sort (O_orb α) (fun i => (TcV.ev t (w i)).val)).trans
        (map_prod (Units.coeHom (E v)) (fun i => TcV.ev t (w i)) (O_orb α)).symm),
    fun _ _ => rfl, hdeg_K, hdeg_rat⟩

end OrbitDegree

end ICCDL
end
end

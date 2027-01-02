-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.GlobalOrbit.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 2929e056729dd013df2c643d9396548b41f4a55b59b25a039cbc09d5151b4a7e.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open MvPolynomial LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree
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

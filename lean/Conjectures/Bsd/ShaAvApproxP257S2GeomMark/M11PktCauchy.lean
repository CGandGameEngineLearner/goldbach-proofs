import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Minimal Cauchy estimate & add_gauss lemmas for Taylor.Good (zero shadow defs).

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Filter Topology

namespace PktCauchy

private def monVal {ι α : Type*} [CommMonoid α] (d : ι →₀ ℕ) (x : ι → α) : α :=
  d.prod fun i n => x i ^ n

private lemma monVal_const {ι : Type*} (d : ι →₀ ℕ) (r : ℝ) :
    monVal d (fun _ => r) = r ^ d.degree := by
  unfold monVal Finsupp.prod
  exact Finset.prod_pow_eq_pow_sum d.support d r

private lemma v_monVal {ι : Type*} (w : World) (d : ι →₀ ℕ) (x : ι → ℂ) :
    w.v (monVal d x) = monVal d (fun i => w.v (x i)) := by
  unfold monVal Finsupp.prod
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_pow _ _ _

private lemma monVal_mul {ι : Type*} (d : ι →₀ ℕ) (x y : ι → ℝ) :
    monVal d (fun i => x i * y i) = monVal d x * monVal d y := by
  unfold monVal Finsupp.prod
  simp_rw [mul_pow]
  exact Finset.prod_mul_distrib

private lemma monVal_mono {ι : Type*} (d : ι →₀ ℕ) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    monVal d x ≤ monVal d y := by
  classical
  unfold monVal Finsupp.prod
  have aux : ∀ s : Finset ι, ∏ i ∈ s, x i ^ d i ≤ ∏ i ∈ s, y i ^ d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (pow_le_pow_left₀ (hx a) (hxy a) (d a)) ih
        (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) (d i))
        (pow_nonneg ((hx a).trans (hxy a)) (d a))
  exact aux d.support

private lemma monVal_nonneg {ι : Type*} (d : ι →₀ ℕ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ monVal d x := by
  unfold monVal Finsupp.prod
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _

private lemma v_sum_le_sum (w : World) {α : Type*} (s : Finset α) (f : α → ℂ) :
    w.v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w.v.add_le (f a) (∑ i ∈ s, f i)]

private lemma separating {ι : Type*} [Fintype ι] (s : Finset (ι →₀ ℕ)) :
    ∃ k : ι → ℕ, Set.InjOn (fun d : ι →₀ ℕ => ∑ i, k i * d i) s := by
  let B := (s.sup fun d => d.support.sup d) + 1
  have hB : 0 < B := Nat.succ_pos _
  let e := Fintype.equivFin ι
  have aux : ∀ (n : ℕ) (f g : Fin n → ℕ), (∀ j, f j < B) → (∀ j, g j < B) →
      ∑ j, B ^ j.val * f j = ∑ j, B ^ j.val * g j → f = g := by
    intro n
    induction n with
    | zero => intro f g _ _ _; funext j; exact j.elim0
    | succ n ih =>
      intro f g hf hg hsum
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
        ← Finset.mul_sum] at hsum
      have h0 : f 0 = g 0 := by
        have := congrArg (· % B) hsum
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at this
        exact this
      have hrest : ∑ j : Fin n, B ^ j.val * f j.succ = ∑ j : Fin n, B ^ j.val * g j.succ :=
        Nat.eq_of_mul_eq_mul_left hB (by omega)
      have htail := ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hf _) (fun j => hg _) hrest
      funext j
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun htail j
  refine ⟨fun i => B ^ (e i).val, fun d hd d' hd' he => DFunLike.ext _ _ fun i => ?_⟩
  have hsum' : ∑ j : Fin (Fintype.card ι), B ^ j.val * d (e.symm j) =
      ∑ j : Fin (Fintype.card ι), B ^ j.val * d' (e.symm j) := by
    rw [← e.sum_comp (fun j => B ^ j.val * d (e.symm j)),
        ← e.sum_comp (fun j => B ^ j.val * d' (e.symm j))]
    simpa using he
  have hbnd (a : ι →₀ ℕ) (ha : a ∈ s) (j : Fin (Fintype.card ι)) : a (e.symm j) < B := by
    by_cases h0 : a (e.symm j) = 0
    · rw [h0]; exact hB
    · exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun i => a i) (Finsupp.mem_support_iff.mpr h0))
        (Finset.le_sup (f := fun d : ι →₀ ℕ => d.support.sup d) ha))
  simpa using congrFun (aux _ (fun j => d (e.symm j)) (fun j => d' (e.symm j))
    (hbnd d hd) (hbnd d' hd') hsum') (e i)

private lemma cauchy_poly_torus {ι : Type*} [Finite ι] (w : World)
    (p : MvPolynomial ι ℂ) (x : ι → ℂ) {B : ℝ}
    (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (p.eval y) ≤ B) (d : ι →₀ ℕ) :
    w.v (p.coeff d * monVal d x) ≤ B := by
  by_cases hd : d ∈ p.support
  · letI := Fintype.ofFinite ι
    obtain ⟨k, hk⟩ := separating p.support
    let m (e : ι →₀ ℕ) := ∑ i, k i * e i
    let c (e : ι →₀ ℕ) := p.coeff e * monVal e x
    have bound (z : ℂ) (hz : w.v z = w.v 1) :
        w.v (∑ e ∈ p.support, c e * z ^ m e) ≤ B := by
      have eq : (∑ e ∈ p.support, c e * z ^ m e) = p.eval (fun i => x i * z ^ k i) := by
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun e _ => ?_
        have hsum_e : ∑ i ∈ e.support, k i * e i = m e :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
        dsimp only [c, monVal, Finsupp.prod]
        have hprod_e : ∏ i ∈ e.support, x i ^ e i = ∏ i : ι, x i ^ e i :=
          Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        have hprod_k : ∏ i : ι, (x i * z ^ k i) ^ e i = (∏ i : ι, x i ^ e i) * z ^ m e := by
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod_e, hprod_k, mul_assoc]
      rw [eq]
      exact h _ fun i => by simp [hz]
    simpa only [one_pow, mul_one] using PktWorld.cauchy w p.support m c hk 1 bound hd
  · have hz : p.coeff d = 0 := by simpa using hd
    rw [hz, zero_mul, map_zero]
    exact (w.v.nonneg _).trans (h x fun _ => rfl)

private def truncPoly {ι : Type*} (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) :
    MvPolynomial ι ℂ :=
  ∑ d ∈ t, MvPolynomial.monomial d (MvPowerSeries.coeff d F)

private lemma coeff_truncPoly_of_mem {ι : Type*} [DecidableEq ι] (t : Finset (ι →₀ ℕ))
    (F : MvPowerSeries ι ℂ) {d : ι →₀ ℕ} (hd : d ∈ t) :
    (truncPoly t F).coeff d = MvPowerSeries.coeff d F := by
  classical
  unfold truncPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hd]

private lemma eval_truncPoly {ι : Type*} (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ)
    (x : ι → ℂ) :
    (truncPoly t F).eval x = ∑ d ∈ t, MvPowerSeries.coeff d F * monVal d x := by
  unfold truncPoly monVal
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.eval_monomial]

private lemma sum_pow_degree_le {ι : Type*} [Finite ι] {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (s : Finset (ι →₀ ℕ)) :
    ∑ d ∈ s, a ^ d.degree ≤ (1 - a)⁻¹ ^ Nat.card ι := by
  classical
  letI := Fintype.ofFinite ι
  let t (i : ι) := s.image (fun d => d i)
  let u := s.image (fun d : ι →₀ ℕ => ⇑d)
  have hsub : u ⊆ Fintype.piFinset t := fun f hf => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hd
  calc ∑ d ∈ s, a ^ d.degree
      = ∑ f ∈ u, ∏ i : ι, a ^ f i := by
        rw [Finset.sum_image DFunLike.coe_injective.injOn]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    _ ≤ ∑ f ∈ Fintype.piFinset t, ∏ i : ι, a ^ f i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg ha _
    _ = ∏ i : ι, ∑ n ∈ t i, a ^ n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : ι, (1 - a)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg ha _) fun i _ => ?_
        have hs := hasSum_geometric_of_lt_one ha ha'
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg ha _)
    _ = (1 - a)⁻¹ ^ Nat.card ι := by simp [Nat.card_eq_fintype_card]

private lemma summable_pow_degree {ι : Type*} [Finite ι] {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Summable (fun d : ι →₀ ℕ => a ^ d.degree) :=
  summable_of_sum_le (fun _ => pow_nonneg ha _) (sum_pow_degree_le ha ha')

lemma sums_unique {ι : Type*} (w : World) {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {a b : ℂ}
    (ha : WorldA.Sums w F x a) (hb : WorldA.Sums w F x b) : a = b := by
  by_contra hne
  have hpos : 0 < w.v (a - b) := w.v.pos (sub_ne_zero.mpr hne)
  have hL : 0 < w.loss 2 := lt_of_lt_of_le zero_lt_one (PktWorld.one_le_loss w (by norm_num))
  let ε := w.v (a - b) / (2 * w.loss 2 + 1)
  have hε : 0 < ε := div_pos hpos (by linarith)
  obtain ⟨sa, hsa⟩ := ha ε hε
  obtain ⟨sb, hsb⟩ := hb ε hε
  classical
  have h1 := hsa (sa ∪ sb) Finset.subset_union_left
  have h2 := hsb (sa ∪ sb) Finset.subset_union_right
  have heq : a - b = ((∑ i ∈ sa ∪ sb, MvPowerSeries.coeff i F * i.prod (fun j n => x j ^ n)) - b) -
      ((∑ i ∈ sa ∪ sb, MvPowerSeries.coeff i F * i.prod (fun j n => x j ^ n)) - a) := by ring
  have hle : w.v (a - b) ≤ w.loss 2 * ε := by
    rw [heq]
    exact (PktWorld.v_sub w _ _).trans (mul_le_mul_of_nonneg_left (max_le h2 h1) hL.le)
  have hlt : w.loss 2 * ε < w.v (a - b) := by
    dsimp only [ε]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  exact hlt.not_ge hle

lemma gauss_coeff_uniform {ι : Type*} [Finite ι] (w : World) {r B : ℝ}
    {F : MvPowerSeries ι ℂ} (hF : WorldA.Gauss w (fun _ => r) F B) (hr : 0 < r)
    (d : ι →₀ ℕ) : w.v (MvPowerSeries.coeff d F) * r ^ d.degree ≤ B := by
  classical
  letI := Fintype.ofFinite ι
  have hbound_a (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      w.v (MvPowerSeries.coeff d F) * (a * r) ^ d.degree ≤ B := by
    choose x hx hx' using fun i : ι => PktWorld.exists_between w (mul_pos ha hr) (mul_lt_of_lt_one_left hr ha1)
    choose z hz hz' using fun i : ι => PktWorld.exists_between w (lt_trans (mul_pos ha hr) (hx i)) (hx' i)
    -- Bound all terms at z uniformly by some M > 0
    obtain ⟨yz, hyz⟩ := hF.converges z hz'
    obtain ⟨sz, hsz⟩ := hyz 1 zero_lt_one
    let M : ℝ := max (w.loss 2) (sz.fold max 0 fun e => w.v (MvPowerSeries.coeff e F * monVal e z))
    have hM_pos : 0 < M := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (PktWorld.one_le_loss w (by norm_num))) (le_max_left _ _)
    have hterm_z (e : ι →₀ ℕ) : w.v (MvPowerSeries.coeff e F) * monVal e (fun i => w.v (z i)) ≤ M := by
      rw [← v_monVal w e z, ← map_mul]
      by_cases he : e ∈ sz
      · have hle_fold : ∀ (s : Finset (ι →₀ ℕ)), e ∈ s → w.v (MvPowerSeries.coeff e F * monVal e z) ≤ s.fold max 0 (fun f => w.v (MvPowerSeries.coeff f F * monVal f z)) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; exact (Finset.notMem_empty _ h).elim
          | insert b s _ ih =>
            intro h; rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp h with rfl | hs
            · exact le_max_left _ _
            · exact (ih hs).trans (le_max_right _ _)
        exact (hle_fold sz he).trans (le_max_right _ _)
      · have h1 := hsz (insert e sz) (Finset.subset_insert e sz)
        have h2 := hsz sz Finset.Subset.rfl
        have hdiff : MvPowerSeries.coeff e F * monVal e z =
            ((∑ f ∈ insert e sz, MvPowerSeries.coeff f F * monVal f z) - yz) -
            ((∑ f ∈ sz, MvPowerSeries.coeff f F * monVal f z) - yz) := by
          unfold monVal; rw [Finset.sum_insert he]; ring
        rw [hdiff]
        exact ((PktWorld.v_sub w _ _).trans (by rw [mul_comm]; exact mul_le_of_le_one_left (PktWorld.loss_nonneg w (by norm_num)) (max_le h1 h2))).trans (le_max_left _ _)
    -- Ratio ρ < 1
    let ρ : ℝ := Finset.univ.fold max 0 (fun i : ι => w.v (x i) / w.v (z i))
    have hρ_le (i : ι) : w.v (x i) / w.v (z i) ≤ ρ := by
      have : ∀ (s : Finset ι), i ∈ s → w.v (x i) / w.v (z i) ≤ s.fold max 0 (fun j => w.v (x j) / w.v (z j)) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro h; exact (Finset.notMem_empty _ h).elim
        | insert b s _ ih =>
          intro h; rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp h with rfl | hs
          · exact le_max_left _ _
          · exact (ih hs).trans (le_max_right _ _)
      exact this Finset.univ (Finset.mem_univ i)
    have hρ_nn : 0 ≤ ρ := by
      have : ∀ (s : Finset ι), 0 ≤ s.fold max 0 (fun j => w.v (x j) / w.v (z j)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert b s _ ih => rw [Finset.fold_insert_idem]; exact ih.trans (le_max_right _ _)
      exact this Finset.univ
    have hρ_lt : ρ < 1 := by
      have : ∀ (s : Finset ι), s.fold max 0 (fun j => w.v (x j) / w.v (z j)) < 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => norm_num
        | insert b s _ ih =>
          rw [Finset.fold_insert_idem]
          exact max_lt ((div_lt_one (lt_trans (mul_pos ha hr) (lt_trans (hx b) (hz b)))).mpr (hz b)) ih
      exact this Finset.univ
    -- Term bound on polytorus |y_i| = |x_i|
    have hterm_y (y : ι → ℂ) (hy : ∀ i, w.v (y i) = w.v (x i)) (e : ι →₀ ℕ) :
        w.v (MvPowerSeries.coeff e F * monVal e y) ≤ M * ρ ^ e.degree := by
      rw [map_mul, v_monVal]
      have hfac : monVal e (fun i => w.v (y i)) ≤ ρ ^ e.degree * monVal e (fun i => w.v (z i)) := by
        rw [← monVal_const, ← monVal_mul]
        refine monVal_mono e (fun i => w.v.nonneg _) fun i => ?_
        rw [hy i]
        have hzp : 0 < w.v (z i) := lt_trans (mul_pos ha hr) (lt_trans (hx i) (hz i))
        exact (div_le_iff₀ hzp).mp (hρ_le i)
      calc w.v (MvPowerSeries.coeff e F) * monVal e (fun i => w.v (y i))
          ≤ w.v (MvPowerSeries.coeff e F) * (ρ ^ e.degree * monVal e (fun i => w.v (z i))) :=
              mul_le_mul_of_nonneg_left hfac (w.v.nonneg _)
        _ = (w.v (MvPowerSeries.coeff e F) * monVal e (fun i => w.v (z i))) * ρ ^ e.degree := by ring
        _ ≤ M * ρ ^ e.degree := mul_le_mul_of_nonneg_right (hterm_z e) (pow_nonneg hρ_nn _)
    -- Apply Cauchy via uniform tail approximation
    have hsum_rho : Summable (fun e : ι →₀ ℕ => M * ρ ^ e.degree) :=
      (summable_pow_degree hρ_nn hρ_lt).mul_left M
    have hle_B : w.v (MvPowerSeries.coeff d F * monVal d x) ≤ B := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      let S := ∑' e : ι →₀ ℕ, M * ρ ^ e.degree
      have hmem : Set.Ioo (S - ε / 2) (S + ε / 2) ∈ 𝓝 S := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp (Tendsto.eventually hsum_rho.hasSum hmem)
      have ht_disj (u : Finset (ι →₀ ℕ)) (hdu : Disjoint (insert d t0) u) :
          ∑ e ∈ u, M * ρ ^ e.degree ≤ ε / 2 := by
        have h1 : S - ε / 2 < ∑ e ∈ insert d t0, M * ρ ^ e.degree := (ht0 (insert d t0) (Finset.subset_insert d t0)).1
        have h2 : ∑ e ∈ insert d t0 ∪ u, M * ρ ^ e.degree ≤ S :=
          hsum_rho.sum_le_tsum (insert d t0 ∪ u) (fun _ _ => mul_nonneg hM_pos.le (pow_nonneg hρ_nn _))
        rw [Finset.sum_union hdu] at h2
        linarith
      rw [← coeff_truncPoly_of_mem (insert d t0) F (Finset.mem_insert_self d t0)]
      refine cauchy_poly_torus w (truncPoly (insert d t0) F) x (fun y hy => ?_) d
      have hyc : y ∈ WorldA.disc w (fun _ => r) := fun i => (hy i).trans_lt (hx' i)
      obtain ⟨yy, hyy⟩ := hF.converges y hyc
      have hsy_eq : WorldA.sum w F y = yy := sums_unique w (Classical.epsilon_spec (hF.converges y hyc)) hyy
      have hvy : w.v yy ≤ B := hsy_eq ▸ hF.bound y hyc
      obtain ⟨sy, hsy⟩ := hyy (ε / 2) hε2
      let u := (insert d t0 ∪ sy) \ insert d t0
      have hdu : Disjoint (insert d t0) u := Finset.disjoint_sdiff
      have hunion : insert d t0 ∪ u = insert d t0 ∪ sy := Finset.union_sdiff_of_subset Finset.subset_union_left
      have hdiff_eq : (truncPoly (insert d t0) F).eval y - yy =
          ((∑ e ∈ insert d t0 ∪ u, MvPowerSeries.coeff e F * monVal e y) - yy) -
          ∑ e ∈ u, MvPowerSeries.coeff e F * monVal e y := by
        rw [eval_truncPoly, Finset.sum_union hdu]; ring
      have h1 : w.v ((∑ e ∈ insert d t0 ∪ u, MvPowerSeries.coeff e F * monVal e y) - yy) ≤ ε / 2 :=
        hsy _ (hunion ▸ Finset.subset_union_right)
      have h2 : w.v (∑ e ∈ u, MvPowerSeries.coeff e F * monVal e y) ≤ ε / 2 :=
        (v_sum_le_sum w u _).trans ((Finset.sum_le_sum fun e _ => hterm_y y hy e).trans (ht_disj u hdu))
      calc w.v ((truncPoly (insert d t0) F).eval y)
          = w.v (((truncPoly (insert d t0) F).eval y - yy) + yy) := by ring_nf
        _ ≤ w.v ((truncPoly (insert d t0) F).eval y - yy) + w.v yy := w.v.add_le _ _
        _ ≤ (w.v ((∑ e ∈ insert d t0 ∪ u, MvPowerSeries.coeff e F * monVal e y) - yy) +
              w.v (∑ e ∈ u, MvPowerSeries.coeff e F * monVal e y)) + w.v yy := by
              rw [hdiff_eq]; have hs := w.v.sub_le ((∑ e ∈ insert d t0 ∪ u, MvPowerSeries.coeff e F * monVal e y) - yy) 0 (∑ e ∈ u, MvPowerSeries.coeff e F * monVal e y); rw [sub_zero, zero_sub, w.v.map_neg] at hs; linarith
        _ ≤ (ε / 2 + ε / 2) + B := by linarith
        _ = B + ε := by ring
    rw [map_mul, v_monVal] at hle_B
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (w.v.nonneg _)) hle_B
    rw [← monVal_const]
    exact monVal_mono d (fun _ => (mul_pos ha hr).le) fun i => (hx i).le
  let φ (a : ℝ) := w.v (MvPowerSeries.coeff d F) * (a * r) ^ d.degree
  have hφ : Continuous φ := ((continuous_id.mul continuous_const).pow d.degree).const_mul _
  suffices φ 1 ≤ B from by simpa [φ] using this
  have hseq : Tendsto (fun n : ℕ => φ (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (φ 1)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp [Function.comp]; push_cast; ring
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact hφ.continuousAt.tendsto.comp h1
  refine le_of_tendsto hseq (Filter.Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact hbound_a (1 - 1 / ((n : ℝ) + 2)) (by have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith); linarith)
    (by have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos one_pos hn; linarith)


lemma add_gauss {X : SAV.AV} [X.Standard] [X.Algebraic] {p : Params X}
    {w : World} {r : ℝ} (h : p.Disc w r) {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i) (j : X.ι) :
    letI := X.add
    WorldA.Gauss w (fun _ => r) ((Inf.lift X.toPV x + p.arc 0).aff i j) (w.loss 2) := by
  have hbase : (p.arc 0).base = 0 := by
    dsimp [Params.arc]; split_ifs with hex
    · exact hex.choose_spec.1
    · rfl
  have hne : X.coord (x + (p.arc 0).base) i ≠ 0 := by
    rw [hbase, add_zero]; exact PktWorld.peak_ne X.toPV w x i hi
  have heq : (Inf.lift X.toPV x + p.arc 0).aff i j =
      (p.arc 0).eval (fun z => PVH.aff X.toPV (x + z) i j) := by
    rw [← SAV.PV.Inf.eval_aff (Inf.lift X.toPV x + p.arc 0) hne]
    exact SAV.PV.Inf.lift_add_eval (p.arc 0) x (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.regAt_aff X.toPV hne j)
  rw [heq]
  exact h.addGaussEval hi j

end PktCauchy
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark

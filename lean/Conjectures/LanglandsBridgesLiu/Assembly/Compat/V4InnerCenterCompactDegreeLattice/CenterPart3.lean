-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart3.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 0bbe743a9eac6016b3ffd24c1da287844bf1c484a8c1d6d24f16649624d4bab4.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section BlockAndCenter

/-- Convert `cdMat` to `TcV.pt` (definitionally equal). -/
lemma cdMat_eq_pt {R : Type} {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) :
    cdMat a b = TcV.pt a b := by
  funext ⟨bl, i, j⟩; cases bl <;> rfl

/-- Any additive functional on `X = Fin r → ℤ` vanishing on all roots in `D`
makes every element of `G` block-diagonal for `e ∘ w`. -/
lemma G_block_diag {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ}
    (hmd : RPar.Roots.Shape G w D)
    (e : TcV.X r →+ ℤ) (he : ∀ d ∈ D, e d.1 = 0)
    {g : (Matrix (Fin n) (Fin n) K)ˣ} (hg : g ∈ G)
    {i j : Fin n} (hij : e (w i) ≠ e (w j)) : g.val i j = 0 := by
  let t : TcV.X r := fun k => e (Pi.single k 1)
  have hpair : ∀ x : TcV.X r, TcV.pair x t = e x := fun x => by
    have hx : x = ∑ k : Fin r, x k • Pi.single k (1 : ℤ) := by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change x k * e (Pi.single k 1) = e (x k • Pi.single k 1)
    rw [map_zsmul, zsmul_eq_mul]
    simp
  have hhi : ∀ s : TcV.X r, (∀ d ∈ D, TcV.pair d.1 s = 0) →
      LiuWeyl.WN.High (RPar.Roots.degree w s) 0 g.val := fun s hs => by
    by_contra hnot
    obtain ⟨d, hd, hne⟩ := RPar.Roots.detectable hmd ⟨g, hg, rfl⟩ hnot
    exact hne (hs d hd)
  rcases hij.lt_or_gt with hlt | hgt
  · have h := hhi t (fun d hd => by rw [hpair]; exact he d hd) i j
    exact h (by simp [RPar.Roots.degree, hpair, hlt])
  · have h := hhi (-t) (fun d hd => by
      have hneg : TcV.pair d.1 (-t) = -TcV.pair d.1 t := by
        simp [TcV.pair, mul_neg, Finset.sum_neg_distrib]
      rw [hneg, hpair, he d hd, neg_zero]) i j
    apply h
    have hn : ∀ x : TcV.X r, TcV.pair x (-t) = -e x := fun x => by
      rw [← hpair]; simp [TcV.pair, mul_neg, Finset.sum_neg_distrib]
    simp [RPar.Roots.degree, hn, hgt]

/-- Pick a cocharacter `v : Fin r → ℤ` separating all distinct weights `w i ≠ w j`. -/
lemma exists_separating_coweight {n r : ℕ} (w : Fin n → TcV.X r) :
    ∃ v : TcV.X r, ∀ i j : Fin n,
      RPar.Roots.degree w v i = RPar.Roots.degree w v j ↔ w i = w j := by
  classical
  let M : ℤ := 1 + ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, |w i k - w j k|
  have hM_pos : 0 < M := by
    have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, |w i k - w j k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  let v : TcV.X r := fun k => M ^ k.val
  refine ⟨v, fun i j => ⟨fun heq => ?_, fun h => by rw [RPar.Roots.degree, RPar.Roots.degree, h]⟩⟩
  by_contra hne
  have hex : ∃ k : Fin r, w i k - w j k ≠ 0 := by
    by_contra! hall
    exact hne (funext fun k => sub_eq_zero.mp (hall k))
  let S : Finset (Fin r) := Finset.univ.filter fun k => w i k - w j k ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k0 := S.max' hS
  have hk0_ne : w i k0 - w j k0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hsum0 : ∑ k : Fin r, (w i k - w j k) * M ^ k.val = 0 := by
    have : TcV.pair (w i) v - TcV.pair (w j) v = 0 := sub_eq_zero.mpr heq
    simp only [TcV.pair, v, ← Finset.sum_sub_distrib, ← sub_mul] at this
    exact this
  have hsplit : (w i k0 - w j k0) * M ^ k0.val =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (w i k - w j k) * M ^ k.val) := by
    have hsub : ∑ k : Fin r, (w i k - w j k) * M ^ k.val =
        (w i k0 - w j k0) * M ^ k0.val +
        ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (w i k - w j k) * M ^ k.val := by
      have h1 : ∀ k : Fin r, k ≠ k0 → ¬k < k0 → w i k - w j k = 0 := by
        intro k hk1 hk2
        by_contra hnz
        have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩)
        exact hk2 (lt_of_le_of_ne hle hk1)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      symm
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2.ne, Finset.mem_univ k⟩
      · intro k hk hnk
        have hk1 : k ≠ k0 := (Finset.mem_erase.mp hk).1
        have hk2 : ¬k < k0 := fun hlt => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        rw [h1 k hk1 hk2, zero_mul]
    linarith
  have hbd_each : ∀ k : Fin r, |w i k - w j k| < M := fun k => by
    have h1 : |w i k - w j k| ≤ ∑ l : Fin r, |w i l - w j l| :=
      Finset.single_le_sum (f := fun l : Fin r => |w i l - w j l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ l : Fin r, |w i l - w j l| ≤ ∑ j' : Fin n, ∑ l : Fin r, |w i l - w j' l| :=
      Finset.single_le_sum (f := fun j' : Fin n => ∑ l : Fin r, |w i l - w j' l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j' : Fin n, ∑ l : Fin r, |w i l - w j' l| ≤
        ∑ i' : Fin n, ∑ j' : Fin n, ∑ l : Fin r, |w i' l - w j' l| :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, ∑ l : Fin r, |w i' l - w j' l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (M - 1) * M ^ k = M ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hlt_pow : |∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0),
      (w i k - w j k) * M ^ k.val| < M ^ k0.val := by
    calc |∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (w i k - w j k) * M ^ k.val|
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), |(w i k - w j k) * M ^ k.val| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (M - 1) * M ^ k.val := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hM_pos.le _)]
          exact mul_le_mul_of_nonneg_right (by have := hbd_each k; omega) (pow_nonneg hM_pos.le _)
      _ ≤ ∑ l ∈ Finset.range k0.val, (M - 1) * M ^ l := by
          have hsub : (Finset.univ.filter (fun k : Fin r => k < k0)).image Fin.val ⊆ Finset.range k0.val := by
            intro l hl
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          rw [← Finset.sum_image (f := fun l => (M - 1) * M ^ l)
            (g := Fin.val) (fun a _ b _ h => Fin.ext h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (by omega) (pow_nonneg hM_pos.le _)
      _ = M ^ k0.val - 1 := hgeom k0.val
      _ < M ^ k0.val := by omega
  have hge_pow : M ^ k0.val ≤ |(w i k0 - w j k0) * M ^ k0.val| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hM_pos.le _)]
    have h1 : 1 ≤ |w i k0 - w j k0| := Int.one_le_abs hk0_ne
    simpa using mul_le_mul_of_nonneg_right h1 (pow_nonneg hM_pos.le _)
  rw [hsplit, abs_neg] at hge_pow
  omega

/-- Over an algebraically closed field, any `x ∈ G` satisfying `deep c 1 x` commutes with
every central torus element `T w t` (`∀ d ∈ D, ev t d.1 = 1`). -/
lemma comm_of_deep {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ}
    (hmd : RPar.Roots.Shape G w D)
    {c : Fin n → ℤ} (hco : ∀ a : Kˣ, ∃ g ∈ G, g.val = Matrix.diagonal fun i => (a ^ c i).val)
    {t : Fin r → Kˣ} (ht : ∀ d ∈ D, TcV.ev t d.1 = 1)
    {x : (Matrix (Fin n) (Fin n) K)ˣ} (hx : x ∈ G)
    (hd : RPar.deep c 1 x.val) : Commute x.val (TcV.T w t) := by
  classical
  obtain ⟨gT, hgT, heT⟩ := hmd.2.2.2.2.1 t
  have hgT_inv : gT.inv = Matrix.diagonal fun k => ((TcV.ev t (w k))⁻¹).val := by
    have hmul : gT.val * Matrix.diagonal (fun k => ((TcV.ev t (w k))⁻¹).val) = 1 := by
      rw [heT, TcV.T, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases h : a = b
      · subst h; simp [mul_inv_cancel₀ (TcV.ev t (w a)).ne_zero]
      · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
    have := congrArg (gT.inv * ·) hmul
    simpa [← mul_assoc, gT.inv_val] using this.symm
  let x' : (Matrix (Fin n) (Fin n) K)ˣ := gT * x * gT⁻¹
  have hx'_val : ∀ i j, x'.val i j = ((TcV.ev t (w i - w j)).val) * x.val i j := fun i j => by
    change (gT.val * x.val * gT.inv) i j = _
    rw [heT, hgT_inv, TcV.T, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_left_comm _ (x.val i j), ← Units.val_mul, mul_comm (x.val i j),
      show (TcV.ev t (w i)) * (TcV.ev t (w j))⁻¹ = TcV.ev t (w i - w j) by
        simp [TcV.ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib]]
  have heq : x'.val = x.val := by
    by_contra hne
    let bad : Finset (Fin n × Fin n) := Finset.univ.filter fun p => x'.val p.1 p.2 ≠ x.val p.1 p.2
    have hbad : bad.Nonempty := by
      by_contra hnb
      apply hne; ext i j
      by_contra hij
      exact hnb ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    let vals : Finset ℤ := bad.image fun p => c p.1 - c p.2
    let m : ℤ := vals.min' (hbad.image _)
    obtain ⟨⟨i0, j0⟩, hmem, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hbad.image _))
    have hdiff_ne : x'.val i0 j0 ≠ x.val i0 j0 := (Finset.mem_filter.mp hmem).2
    have hm_pos : 0 < m := by
      by_contra hle
      push_neg at hle
      have h1 : x.val i0 j0 = (1 : Matrix (Fin n) (Fin n) K) i0 j0 :=
        hd.entry (show c i0 - c j0 < 1 by rw [hm_eq]; omega)
      rw [hx'_val, h1] at hdiff_ne
      by_cases hij : i0 = j0
      · subst hij; simp [TcV.ev] at hdiff_ne
      · simp [Matrix.one_apply_ne hij] at hdiff_ne
    have hlt_eq : ∀ i j, c i - c j < m → x'.val i j = x.val i j := fun i j hij => by
      by_contra hnd
      have hle : m ≤ c i - c j := Finset.min'_le vals _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, rfl⟩)
      omega
    let z : (Matrix (Fin n) (Fin n) K)ˣ := x' * x⁻¹
    have hzG : z ∈ G := G.mul_mem (G.mul_mem (G.mul_mem hgT hx) (G.inv_mem hgT)) (G.inv_mem hx)
    have hxinv_eq : x.inv = x.val⁻¹ := (Matrix.inv_eq_right_inv x.val_inv).symm
    have hdi : RPar.deep c 1 x.inv := hxinv_eq ▸ hd.inv (by norm_num)
    have hz_sub : z.val - 1 = (x'.val - x.val) * x.inv := by
      change x'.val * x.inv - 1 = _
      rw [sub_mul, x.val_inv]
    have hz_deep : ∀ i j, c i - c j < m → z.val i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
      intro i j hij
      rw [← sub_eq_zero]
      change (z.val - 1) i j = 0
      rw [hz_sub, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : c i - c k < m
      · rw [Matrix.sub_apply, hlt_eq i k h1, sub_self, zero_mul]
      · have h2 : c k - c j < 1 := by omega
        rw [hdi.entry h2]
        by_cases hkj : k = j
        · subst hkj; omega
        · rw [Matrix.one_apply_ne hkj, mul_zero]
    have hz_entry : z.val i0 j0 = x'.val i0 j0 - x.val i0 j0 := by
      have : (z.val - 1) i0 j0 = x'.val i0 j0 - x.val i0 j0 := by
        rw [hz_sub, Matrix.mul_apply]
        rw [Finset.sum_eq_single j0]
        · rw [Matrix.sub_apply, hdi.entry (by omega), Matrix.one_apply_eq, mul_one]
        · intro k _ hkj
          by_cases h1 : c i0 - c k < m
          · rw [Matrix.sub_apply, hlt_eq i0 k h1, sub_self, zero_mul]
          · rw [hdi.entry (by
                have : c i0 - c j0 = m := hm_eq
                omega),
              Matrix.one_apply_ne hkj, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ j0) hc
      have hne0 : i0 ≠ j0 := fun h => by subst h; simp at hm_eq; omega
      simpa [Matrix.sub_apply, Matrix.one_apply_ne hne0] using this
    let L : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => if c i - c j = m then z.val i j else 0
    have hL_lie : LiuWeyl.WG.lie (TcV.pts G) L := by
      intro f hf
      have hf' : ∀ g ∈ G, eval (cdMat g.val g.inv) (TcV.up f) = 0 := fun g hg => by
        rw [cdMat_eq_pt]
        exact (TcV.van_up f).mpr hf g hg
      have h0 := lie_of_deep hco hzG hm_pos hz_deep (TcV.up f) hf'
      rw [TcV.up, MvPolynomial.eval₂_rename] at h0
      have hfun : (fun z : Fin n × Fin n =>
          Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 (true, z.1, z.2)) +
          Polynomial.X * Polynomial.C (cdMat L (-L) (true, z.1, z.2))) =
        (fun z : Fin n × Fin n =>
          Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) z.1 z.2) +
          Polynomial.C (L z.1 z.2) * Polynomial.X) := funext fun ⟨a, b⟩ => by
        change Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) a b) +
          Polynomial.X * Polynomial.C (L a b) =
          Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) a b) +
          Polynomial.C (L a b) * Polynomial.X
        rw [mul_comm Polynomial.X]
      exact (congrArg (fun g => (MvPolynomial.eval₂ Polynomial.C g f).coeff 1) hfun).symm.trans h0
    have hL_ne : L i0 j0 ≠ 0 := by
      have hm0 : c i0 - c j0 = m := hm_eq
      change (if c i0 - c j0 = m then z.val i0 j0 else 0) ≠ 0
      rw [if_pos hm0, hz_entry]
      exact sub_ne_zero.mpr hdiff_ne
    have hij0 : i0 ≠ j0 := fun h => by
      have hm0 : c i0 - c j0 = m := hm_eq
      subst h; simp at hm0; omega
    obtain ⟨b, hbD⟩ := RPar.Roots.witness hmd hL_lie hij0 hL_ne
    have hev1 : TcV.ev t (w i0 - w j0) = 1 := ht _ hbD
    apply hdiff_ne
    rw [hx'_val, hev1, Units.val_one, one_mul]
  have : gT.val * x.val = x.val * gT.val := by
    have h1 : gT.val * x.val * gT.inv = x.val := heq
    have h2 := congrArg (· * gT.val) h1
    simpa [mul_assoc, gT.inv_val] using h2
  rw [← heT]
  exact this.symm

/-- Exact characterization of the center of `G` over an algebraically closed field:
`g ∈ Z(G) ↔ ∃ t : Fin r → Kˣ, g.val.val = T w t ∧ ∀ d ∈ D, ev t d.1 = 1`. -/
lemma center_iff_torus {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ}
    (hmd : RPar.Roots.Shape G w D) (g : G) :
    g ∈ Subgroup.center G ↔ ∃ t : Fin r → Kˣ, g.val.val = TcV.T w t ∧ ∀ d ∈ D, TcV.ev t d.1 = 1 := by
  constructor
  · intro hg
    have hcomm : ∀ t : Fin r → Kˣ, Commute g.val.val (TcV.T w t) := fun t => by
      obtain ⟨h, hh, heh⟩ := hmd.2.2.2.2.1 t
      rw [← heh]
      have hc := Subgroup.mem_center_iff.mp hg ⟨h, hh⟩
      exact congrArg (fun u : G => u.val.val) hc.symm
    obtain ⟨t, ht⟩ := hmd.2.2.2.2.2.1 g.val g.property hcomm
    refine ⟨t, ht, fun d hd => ?_⟩
    obtain ⟨⟨hd_ne, A, hpin⟩, _, _⟩ := (hmd.2.2.2.2.2.2 d.1 d.2).mp hd
    obtain ⟨i, j, hA_ne, hwij⟩ := RPar.Roots.pinEntry hpin
    have hij : i ≠ j := fun e => hd_ne (by rw [← hwij, e, sub_self])
    have hA_lie : LiuWeyl.WG.lie (TcV.pts G) A := RPar.Roots.pinLie hpin
    have hA_wt : LiuWeyl.WY.OnWeight (TcV.pts G) (LiuWeyl.WG.wt i j) A := by
      intro a b hab v hv
      obtain ⟨b0, hb0⟩ := RPar.Roots.recoverDeg hmd.2.2.2.1 hv hmd
      have hsub : w a - w b = w i - w j := (hpin.2.1 a b hab).trans hwij.symm
      change v a - v b = v i - v j
      rw [← hb0 a, ← hb0 b, ← hb0 i, ← hb0 j, ← RPar.Roots.pair_sub, ← RPar.Roots.pair_sub, hsub]
    obtain ⟨R⟩ := LiuWeyl.WY.RootLine.exists_line (TcV.gd G) hmd.irr hmd.closed
      (RPar.Roots.torparam hmd) (RPar.Roots.maxt hmd) hA_lie hA_wt hij hA_ne
    obtain ⟨u, huG, hu_eq⟩ := R.u_mem 1
    have hcu : g.val.val * u.val = u.val * g.val.val :=
      congrArg (fun q : G => q.val.val) (Subgroup.mem_center_iff.mp hg ⟨u, huG⟩).symm
    rw [ht, hu_eq] at hcu
    have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hcu
    rw [TcV.T, Matrix.diagonal_mul, Matrix.mul_diagonal, R.u_coord 1, mul_one] at hent
    have hne : A i j ≠ 0 := hA_ne
    have h1 : (TcV.ev t (w i)).val = (TcV.ev t (w j)).val :=
      mul_right_cancel₀ hne (by rw [hent, mul_comm])
    have h2 : TcV.ev t (w i) = TcV.ev t (w j) := Units.ext h1
    rw [← hwij, show TcV.ev t (w i - w j) = TcV.ev t (w i) / TcV.ev t (w j) by
      simp [TcV.ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib],
      h2, div_self']
  · rintro ⟨t, ht, hroot⟩
    apply Subgroup.mem_center_iff.mpr
    obtain ⟨v, hv⟩ := exists_separating_coweight w
    let e : Fin n → ℤ := RPar.Roots.degree w v
    have he_co : LiuWeyl.WY.co (TcV.pts G) e := hmd.co v
    have hco_pos : ∀ a : Kˣ, ∃ u ∈ G, u.val = Matrix.diagonal fun i => (a ^ e i).val :=
      fun a => he_co a
    have hco_neg : ∀ a : Kˣ, ∃ u ∈ G, u.val = Matrix.diagonal fun i => (a ^ (-e i)).val :=
      fun a => (TcV.gd G).co_neg he_co a
    have hcell_comm : ∀ x ∈ RPar.cell (TcV.pts G) e, Commute x (TcV.T w t) := by
      rintro _ ⟨⟨x, hxG, rfl⟩, hopen⟩
      let p : Matrix (Fin n) (Fin n) K := LiuWeyl.WN.reduce e x.val
      obtain ⟨pu, hpuG, hpu⟩ := RPar.reduceMem (TcV.gd G) hmd.closed he_co ⟨x, hxG, rfl⟩ hopen
      have hp_hi : LiuWeyl.WN.High e 0 p := LiuWeyl.WN.reduce_high e x.val
      have hl_lo : LiuWeyl.WN.Lower e (p * x.val) := LiuWeyl.WN.reduce_lower hopen
      let l : (Matrix (Fin n) (Fin n) K)ˣ := pu * x
      have hlG : l ∈ G := G.mul_mem hpuG hxG
      have hl_deep : RPar.deep (-e) 1 l.val := by
        apply RPar.deep_of_lower
        change LiuWeyl.WN.Lower e (pu.val * x.val)
        rwa [hpu]
      have hl_comm : Commute l.val (TcV.T w t) := comm_of_deep hmd hco_neg hroot hlG hl_deep
      let m : Matrix (Fin n) (Fin n) K := LiuWeyl.WC.ray e p 0
      obtain ⟨mu, hmuG, hmu⟩ := LiuWeyl.WC.ray_limit (TcV.gd G) hmd.closed he_co
        ⟨pu, hpuG, hpu⟩ hp_hi
      have hm_blk : LiuWeyl.WG.block e m := RPar.blk_ray hp_hi
      have hm_comm : Commute m (TcV.T w t) := by
        ext i j
        rw [TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases heij : e i = e j
        · rw [(hv i j).mp heij, mul_comm]
        · rw [hm_blk i j heij, zero_mul, mul_zero]
      let u : (Matrix (Fin n) (Fin n) K)ˣ := mu⁻¹ * pu
      have huG : u ∈ G := G.mul_mem (G.inv_mem hmuG) hpuG
      have hmu_v : mu.val = m := hmu
      have hm_inv_blk : LiuWeyl.WG.block e mu.inv := by
        have hmu_u : IsUnit m := hmu_v ▸ mu.isUnit
        have heqi : mu.inv = m⁻¹ := by
          rw [← hmu_v]; exact (Matrix.inv_eq_right_inv mu.val_inv).symm
        rw [heqi]
        exact RPar.blk_inv hm_blk hmu_u
      have hu_hi : LiuWeyl.WN.High e 0 u.val := by
        change LiuWeyl.WN.High e 0 (mu.inv * pu.val)
        rw [hpu]
        exact (RPar.blk_high hm_inv_blk).mul hp_hi
      have hu_deep : RPar.deep e 1 u.val := by
        apply RPar.deep.of_entry
        intro i j hij
        by_cases heij : e i = e j
        · have hdiag_p : ∀ a b, e a = e b → p a b = m a b := fun a b hab => by
            simp [m, LiuWeyl.WC.ray, hab]
          change (mu.inv * pu.val) i j = (1 : Matrix (Fin n) (Fin n) K) i j
          rw [hpu, Matrix.mul_apply]
          have h1 : ∑ k : Fin n, mu.inv i k * p k j = ∑ k : Fin n, mu.inv i k * m k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hik : e i = e k
            · rw [hdiag_p k j (hik.symm.trans heij)]
            · rw [hm_inv_blk i k hik, zero_mul, zero_mul]
          rw [h1, ← Matrix.mul_apply, ← show mu.val = m from hmu, mu.inv_val]
        · have hlt : e i < e j := lt_of_le_of_ne (by omega) heij
          have hne : i ≠ j := fun h => heij (congrArg e h)
          rw [hu_hi i j (sub_neg.mpr hlt), Matrix.one_apply_ne hne]
      have hu_comm : Commute u.val (TcV.T w t) := comm_of_deep hmd hco_pos hroot huG hu_deep
      have hcomm_x : Commute (mu.val * u.val) (TcV.T w t) := by
        rw [hmu]
        exact hm_comm.mul_left hu_comm
      have hx_fac : x = (mu * u)⁻¹ * l := by dsimp [u, l]; group
      rw [hx_fac, Units.val_mul]
      exact (Commute.units_inv_left hcomm_x).mul_left hl_comm
    have hvan_all : ∀ i j : Fin n,
        ∀ x ∈ TcV.pts G, (x * TcV.T w t - TcV.T w t * x) i j = 0 := fun i j => by
      let f : LiuWeyl.WG.P K n :=
        (∑ k : Fin n, X (i, k) * C ((TcV.T w t) k j)) -
        (∑ k : Fin n, C ((TcV.T w t) i k) * X (k, j))
      let q : LiuWeyl.WG.P K n := LiuWeyl.WN.cellPoly e (1 : Matrix (Fin n) (Fin n) K)
      have hprod : LiuWeyl.WG.zero (TcV.pts G) (f * q) := fun x hx => by
        change LiuWeyl.WG.ev x (f * q) = 0
        rw [map_mul]
        by_cases hq0 : LiuWeyl.WG.ev x q = 0
        · rw [hq0, mul_zero]
        · have hopen : LiuWeyl.WN.OpenCell e x := by
            simpa [q, LiuWeyl.WG.ev_self, one_mul] using
              (LiuWeyl.WN.cell_open e (1 : Matrix (Fin n) (Fin n) K) x).mp hq0
          have hc := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hcell_comm x ⟨hx, hopen⟩)
          have hf0 : LiuWeyl.WG.ev x f = 0 := by
            simp only [f, map_sub, map_sum, map_mul, LiuWeyl.WG.ev, aeval_X, aeval_C]
            change (∑ k, x i k * (TcV.T w t) k j) - (∑ k, (TcV.T w t) i k * x k j) = 0
            exact sub_eq_zero.mpr (by simpa [Matrix.mul_apply] using hc)
          rw [hf0, zero_mul]
      have hq_nz : ¬LiuWeyl.WG.zero (TcV.pts G) q := fun hz =>
        (LiuWeyl.WN.cell_open e (1 : Matrix (Fin n) (Fin n) K) 1).mpr
          (by simpa using LiuWeyl.WN.open_cell_one (E := K) e) (hz _ (TcV.gd G).one)
      have hf_zero : LiuWeyl.WG.zero (TcV.pts G) f :=
        (hmd.irr f q hprod).resolve_right hq_nz
      intro x hx
      have hf0 := hf_zero x hx
      simp only [f, LiuWeyl.WG.ev, map_sub, map_sum, map_mul, aeval_X, aeval_C, eval_X, eval_C] at hf0
      simpa [LiuWeyl.WG.coords, Matrix.sub_apply, Matrix.mul_apply] using hf0
    intro h
    apply Subtype.ext; apply Units.ext
    change (h.val * g.val).val = (g.val * h.val).val
    rw [Units.val_mul, Units.val_mul, ht]
    ext i j
    exact sub_eq_zero.mp (hvan_all i j h.val.val ⟨h.val, h.property, rfl⟩)

end BlockAndCenter

section ZModDescent

/-- In characteristic `p`, if `J_G ⊆ B[σ]` is the radical of an ideal generated over `ZMod p`,
then `J_G = (J_G ∩ (ZMod p)[σ]) · B[σ]`. -/
lemma radical_descent_zmod {p : ℕ} [Fact p.Prime] {σ B : Type*}
    [Field B] [CharP B p] (I0 : Ideal (MvPolynomial σ (ZMod p)))
    (J : Ideal (MvPolynomial σ B))
    (hJ : J = (I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).radical) :
    letI : Algebra (ZMod p) B := ZMod.algebra B p
    let J0 : Ideal (MvPolynomial σ (ZMod p)) :=
      J.comap (MvPolynomial.map (algebraMap (ZMod p) B))
    J0.map (MvPolynomial.map (algebraMap (ZMod p) B)) = J := by
  classical
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  have hcast : ZMod.castHom (dvd_refl p) B = algebraMap (ZMod p) B := rfl
  intro J0
  let J' : Ideal (MvPolynomial σ B) := J0.map (MvPolynomial.map (algebraMap (ZMod p) B))
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  · have hI0_le : I0 ≤ J0 := by
      intro f hf
      change MvPolynomial.map (algebraMap (ZMod p) B) f ∈ J
      rw [hJ]
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ hf)
    have hI0B_le : I0.map (MvPolynomial.map (algebraMap (ZMod p) B)) ≤ J' :=
      Ideal.map_mono hI0_le
    -- Step 1: x^p ∈ J' → x ∈ J' (using linear independence of p-th powers over ZMod p).
    let b := Module.Basis.ofVectorSpace (ZMod p) B
    have hbp_li : LinearIndependent (ZMod p) (fun i => (b i) ^ p) := by
      rw [linearIndependent_iff']
      intro s c hsum i hi
      have hp_eq : (∑ j ∈ s, c j • b j) ^ p = ∑ j ∈ s, c j • (b j) ^ p := by
        rw [← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frobenius_def]
        change (algebraMap (ZMod p) B (c j) * b j) ^ p = algebraMap (ZMod p) B (c j) * (b j) ^ p
        rw [mul_pow, ← map_pow, ZMod.pow_card]
      have h0 : (∑ j ∈ s, c j • b j) ^ p = 0 := hp_eq.trans hsum
      exact linearIndependent_iff'.mp b.linearIndependent s c
        ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp h0) i hi
    have hpow_mem : ∀ x : MvPolynomial σ B, x ^ p ∈ J' → x ∈ J' := by
      intro x hxp
      have hfin : ∀ y : MvPolynomial σ B,
          ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex (ZMod p) B))
          (f : _ → MvPolynomial σ (ZMod p)),
          y = ∑ i ∈ s, C (b i) * MvPolynomial.map (algebraMap (ZMod p) B) (f i) := by
        intro y
        induction y using MvPolynomial.induction_on' with
        | add a c ha hc =>
          obtain ⟨sa, fa, rfl⟩ := ha
          obtain ⟨sc, fc, rfl⟩ := hc
          refine ⟨sa ∪ sc, fun i => (if i ∈ sa then fa i else 0) + (if i ∈ sc then fc i else 0), ?_⟩
          simp_rw [map_add, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left]
            · exact Finset.sum_congr rfl fun i hi => by simp [hi]
            · intro i _ hi; simp [hi]
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · exact Finset.sum_congr rfl fun i hi => by simp [hi]
            · intro i _ hi; simp [hi]
        | monomial α c =>
          let r := b.repr c
          refine ⟨r.support, fun i => monomial α (r i), ?_⟩
          have hc_eq : c = ∑ i ∈ r.support, algebraMap (ZMod p) B (r i) * b i := by
            have h1 := (b.linearCombination_repr c).symm
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
            exact h1.trans (Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)
          have hmon_eq : monomial α c = C c * monomial α (1 : B) := by
            rw [C_mul_monomial, mul_one]
          rw [hmon_eq, hc_eq, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_monomial, map_mul, show C (algebraMap (ZMod p) B (r i)) * C (b i) * monomial α (1 : B) =
            C (b i) * (C (algebraMap (ZMod p) B (r i)) * monomial α (1 : B)) by ring,
            C_mul_monomial, mul_one]
      obtain ⟨s, f, rfl⟩ := hfin x
      have hxpow : (∑ i ∈ s, C (b i) * MvPolynomial.map (algebraMap (ZMod p) B) (f i)) ^ p =
          ∑ i ∈ s, C ((b i) ^ p) * MvPolynomial.map (algebraMap (ZMod p) B) ((f i) ^ p) := by
        rw [← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobenius_def, mul_pow, show (C (b i) : MvPolynomial σ B) ^ p = C ((b i) ^ p) from
          (C_pow (b i) p).symm,
          show (MvPolynomial.map (algebraMap (ZMod p) B) (f i)) ^ p =
            MvPolynomial.map (algebraMap (ZMod p) B) ((f i) ^ p) from
          (map_pow (MvPolynomial.map (algebraMap (ZMod p) B)) (f i) p).symm]
      rw [hxpow] at hxp
      have hW_li : LinearIndependent (ZMod p) (fun i : s => (b i.val) ^ p) :=
        hbp_li.comp Subtype.val Subtype.val_injective
      let W : Submodule (ZMod p) B := Submodule.span (ZMod p) (Set.range fun i : s => (b i.val) ^ p)
      let bW : Module.Basis s (ZMod p) W :=
        Module.Basis.span hW_li
      obtain ⟨projW, hprojW⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
      have hfi_mem : ∀ i ∈ s, f i ∈ J0 := fun i hi => by
        let ℓ : B →ₗ[ZMod p] ZMod p := (bW.coord ⟨i, hi⟩).comp projW
        have hℓ_diag : ∀ j ∈ s, ℓ ((b j) ^ p) = if j = i then 1 else 0 := fun j hj => by
          have hmem : (b j) ^ p ∈ W := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
          have h1 : projW ((b j) ^ p) = ⟨(b j) ^ p, hmem⟩ :=
            LinearMap.congr_fun hprojW ⟨(b j) ^ p, hmem⟩
          change bW.coord ⟨i, hi⟩ (projW ((b j) ^ p)) = _
          rw [h1]
          have h2 : (⟨(b j) ^ p, hmem⟩ : W) = bW ⟨j, hj⟩ :=
            Subtype.ext (by change (b j) ^ p = (Module.Basis.span hW_li ⟨j, hj⟩).val; rw [Module.Basis.span_apply])
          rw [h2, Module.Basis.coord_apply, Module.Basis.repr_self]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, show (⟨j, hj⟩ : s) ≠ ⟨i, hi⟩ from fun e => hji (congrArg Subtype.val e)]
        have hret := liftCoeff_mul_map_mem ℓ (q := 1) hxp
        rw [one_mul, map_sum] at hret
        have heq_sum : ∑ j ∈ s, liftCoeff ℓ (C ((b j) ^ p) * MvPolynomial.map (algebraMap (ZMod p) B) ((f j) ^ p)) =
            (f i) ^ p := by
          have hterm : ∀ j ∈ s, liftCoeff ℓ (C ((b j) ^ p) * MvPolynomial.map (algebraMap (ZMod p) B) ((f j) ^ p)) =
              if j = i then (f j) ^ p else 0 := fun j hj => by
            ext α
            rw [liftCoeff_coeff, coeff_C_mul, coeff_map,
              show (b j) ^ p * algebraMap (ZMod p) B (((f j) ^ p).coeff α) =
                ((f j) ^ p).coeff α • (b j) ^ p by rw [Algebra.smul_def, mul_comm],
              ℓ.map_smul, hℓ_diag j hj, smul_eq_mul]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i, if_pos hi]
        rw [heq_sum] at hret
        change MvPolynomial.map (algebraMap (ZMod p) B) (f i) ∈ J
        rw [hJ]
        have hfp : MvPolynomial.map (algebraMap (ZMod p) B) ((f i) ^ p) ∈ J := hret
        rw [map_pow] at hfp
        rw [hJ] at hfp
        obtain ⟨k, hk⟩ := hfp
        exact ⟨p * k, by rwa [pow_mul]⟩
      exact J'.sum_mem fun i hi => J'.mul_mem_left _ (Ideal.mem_map_of_mem _ (hfi_mem i hi))
    have hpow_iter : ∀ m : ℕ, ∀ x : MvPolynomial σ B, x ^ (p ^ m) ∈ J' → x ∈ J' := by
      intro m
      induction m with
      | zero => intro x hx; simpa using hx
      | succ m ih =>
        intro x hx
        rw [pow_succ, pow_mul] at hx
        exact ih x (hpow_mem _ hx)
    intro x hx
    rw [hJ] at hx
    obtain ⟨k, hk⟩ := hx
    have hle : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have hpk : x ^ (p ^ k) ∈ I0.map (MvPolynomial.map (algebraMap (ZMod p) B)) := by
      rw [show p ^ k = k + (p ^ k - k) by omega, pow_add]
      exact Ideal.mul_mem_right _ _ hk
    exact hpow_iter k x (hI0B_le hpk)

end ZModDescent

end ICCDL

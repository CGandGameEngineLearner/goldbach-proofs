import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay

noncomputable section
namespace GeoCD

def lam (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2)

def invStereo (z : ℂ) : X :=
  ![lam z * z.re, lam z * z.im, lam z - 1]

def stereo (x : X) : ℂ := (⟨x 0 / (1 + x 2), x 1 / (1 + x 2)⟩ : ℂ)

theorem lam_pos (z : ℂ) : 0 < lam z := by
  unfold lam
  positivity

theorem lam_le_two (z : ℂ) : lam z ≤ 2 := by
  unfold lam
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖z‖]

theorem one_le_lam {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 ≤ lam z := by
  unfold lam
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

theorem lam_sub_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |lam z - lam w| ≤ 4 * ‖z - w‖ := by
  have h : lam z - lam w =
      2 * (‖w‖ - ‖z‖) * (‖w‖ + ‖z‖) / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    unfold lam
    field_simp
    ring
  rw [h, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + ‖z‖), abs_of_pos (by positivity : 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)),
      div_le_iff₀ (by positivity)]
  have h₁ : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := (abs_sub_comm _ _).trans_le
    (abs_norm_sub_norm_le z w)
  have h₂ : 1 ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  calc
    _ ≤ 2 * ‖z - w‖ * 2 := by gcongr; linarith
    _ = 4 * ‖z - w‖ * 1 := by ring
    _ ≤ _ := by gcongr

theorem invStereo_sphere (z : ℂ) : sphere (invStereo z) := by
  simp [sphere, dot, Fin.sum_univ_succ, invStereo, lam, Complex.sq_norm, Complex.normSq_apply]
  have hp : 0 < 1 + (z.re * z.re + z.im * z.im) := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  field_simp
  ring

theorem stereo_invStereo (z : ℂ) : stereo (invStereo z) = z := by
  have hp := (lam_pos z).ne'
  apply Complex.ext <;> simp [stereo, invStereo, hp, mul_div_cancel_left₀]

theorem invStereo_stereo {x : X} (hx : sphere x) (hp : 0 < 1 + x 2) :
    invStereo (stereo x) = x := by
  have he : x 0 * x 0 + x 1 * x 1 = (1 - x 2) * (1 + x 2) := by
    simp [sphere, dot, Fin.sum_univ_succ] at hx
    nlinarith
  have hs : 1 + ‖stereo x‖ ^ 2 = 2 / (1 + x 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [stereo]
    field_simp
    nlinarith
  have h : lam (stereo x) = 1 + x 2 := by rw [lam, hs]; field_simp
  funext i
  unfold invStereo
  rw [h]
  fin_cases i <;> simp [stereo, hp.ne', mul_div_cancel₀]

theorem chord_invStereo_sq (z w : ℂ) :
    chord (invStereo z) (invStereo w) ^ 2 = ‖z - w‖ ^ 2 * (lam z * lam w) := by
  have ha : lam z * (1 + (z.re * z.re + z.im * z.im)) = 2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, lam, div_mul_cancel₀ _ (by positivity)]
  have hb : lam w * (1 + (w.re * w.re + w.im * w.im)) = 2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, lam, div_mul_cancel₀ _ (by positivity)]
  rw [chord, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_succ, invStereo, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linear_combination (lam z - lam w) * ha + (lam w - lam z) * hb

theorem chord_invStereo (z w : ℂ) :
    chord (invStereo z) (invStereo w) = ‖z - w‖ * Real.sqrt (lam z * lam w) := by
  have h := chord_invStereo_sq z w
  have hp := lam_pos z
  have hq := lam_pos w
  have hs : (‖z - w‖ * Real.sqrt (lam z * lam w)) ^ 2 =
      ‖z - w‖ ^ 2 * (lam z * lam w) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (by unfold chord; positivity) (by positivity)).mp (h.trans hs.symm)

theorem chart_chord_bounds {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z - w‖ ≤ chord (invStereo z) (invStereo w) ∧
      chord (invStereo z) (invStereo w) ≤ 2 * ‖z - w‖ := by
  rw [chord_invStereo, mul_comm (2 : ℝ)]
  have h₁ := one_le_mul_of_one_le_of_one_le (one_le_lam hz) (one_le_lam hw)
  have h₂ : lam z * lam w ≤ 2 * 2 :=
    mul_le_mul (lam_le_two z) (lam_le_two w) (lam_pos w).le (by norm_num)
  constructor
  · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_sqrt.mpr h₁)
  · gcongr
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

theorem good.exists_edge {n : ℕ} {x : Fin n → X} (hx : good n x) (hn : 3 ≤ n) (i : Fin n) : ∃ j, edge x i j := by
  have hcard : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _ (fun l => dot (x i) (x l)) hcard
  have hji := (Finset.mem_erase.mp hj).1
  have hi : x i ⬝ᵥ x i = 1 := hx.1 i
  have hj' : x j ⬝ᵥ x j = 1 := hx.1 j
  let u := x i + x j
  have hmax (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : u ⬝ᵥ x k < u ⬝ᵥ x i := by
    have hm : x i ⬝ᵥ x k ≤ x i ⬝ᵥ x j :=
      hjmax k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
    have hlt : x j ⬝ᵥ x k < 1 :=
      dot_lt_one (hx.1 j) (hx.1 k) (hx.2.ne hkj.symm)
    rw [show u = x i + x j from rfl, add_dotProduct, add_dotProduct,
      dotProduct_comm (x j) (x i)]
    linarith
  have hu : u ≠ 0 := by
    have hlt : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simpa using hji.symm),
        Finset.card_singleton]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    intro heq
    simpa [heq] using hmax k hk.1 hk.2
  obtain ⟨r,hr,hr'⟩ := unit_scale hu
  refine ⟨j, hji.symm, r • u, hr', ?_, ?_⟩
  · change (r • u) ⬝ᵥ x i = (r • u) ⬝ᵥ x j
    rw [smul_dotProduct, smul_dotProduct,
      show u = x i + x j from rfl, add_dotProduct, add_dotProduct,
      hi, hj', dotProduct_comm (x j) (x i), add_comm]
  · intro k hki hkj
    change (r • u) ⬝ᵥ x k < (r • u) ⬝ᵥ x i
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hmax k hki hkj) hr


open scoped Matrix Classical

variable {n : ℕ} {x : Fin n → X} {i j k : Fin n} {q Q : ℝ}

def IsPlane (x : Fin n → X) (i j k : Fin n) (v : X) : Prop :=
  v ⬝ᵥ x i = 1 ∧ v ⬝ᵥ x j = 1 ∧ v ⬝ᵥ x k = 1 ∧
    ∀ l, l ≠ i → l ≠ j → l ≠ k → v ⬝ᵥ x l < 1

def plane (x : Fin n → X) (i j k : Fin n) : X := Classical.epsilon (IsPlane x i j k)

lemma face.plane_spec (hf : face x i j k) (hx : net q Q n x) (hQ : Q < H n)
    (h4 : noFour x) : IsPlane x i j k (plane x i j k) := by
  apply Classical.epsilon_spec
  obtain ⟨ij, ik, jk, z, hz, hj, hk, h⟩ := hf
  have hp : 0 < dot z (x i) := by linarith [hx.support_pos hQ hz h]
  refine ⟨(dot z (x i))⁻¹ • z, ?_⟩
  have hu (l) : ((dot z (x i))⁻¹ • z) ⬝ᵥ x l = dot z (x l) / dot z (x i) := by
    rw [smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
    rfl
  refine ⟨by rw [hu, div_self hp.ne'], by rw [hu, ← hj, div_self hp.ne'],
    by rw [hu, ← hk, div_self hp.ne'], ?_⟩
  intro l li lj lk
  rw [hu, div_lt_one hp]
  exact h4.strict ij ik jk hz hj hk h l li lj lk

lemma IsPlane.le_one {v : X} (hv : IsPlane x i j k v) (l : Fin n) : v ⬝ᵥ x l ≤ 1 := by
  by_cases hi : l = i
  · exact hi.symm ▸ hv.1.le
  by_cases hj : l = j
  · exact hj.symm ▸ hv.2.1.le
  by_cases hk : l = k
  · exact hk.symm ▸ hv.2.2.1.le
  exact (hv.2.2.2 l hi hj hk).le

lemma cone_coordinates {u v y : X} (hd : (u ⨯₃ v) ⬝ᵥ y ≠ 0) (w : X) :
    ∃ a b c : ℝ, w = a • u + b • v + c • y := by
  let d := (u ⨯₃ v) ⬝ᵥ y
  have h : d • w = ((v ⨯₃ y) ⬝ᵥ w) • u + ((y ⨯₃ u) ⬝ᵥ w) • v + ((u ⨯₃ v) ⬝ᵥ w) • y := by
    funext l
    fin_cases l <;> simp [d, dotProduct, cross_apply, Fin.sum_univ_succ] <;> ring
  have h' := congrArg (fun z : X => d⁻¹ • z) h
  change d ≠ 0 at hd
  simp only [inv_smul_smul₀ hd, smul_add, smul_smul] at h'
  exact ⟨_, _, _, h'⟩

def RadialCell (x : Fin n → X) (i j k : Fin n) (w : X) : Prop :=
  face x i j k ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ w = a • x i + b • x j + c • x k

def RadialInterior (x : Fin n → X) (i j k : Fin n) (w : X) : Prop :=
  face x i j k ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ w = a • x i + b • x j + c • x k

private lemma dot_coords {w : X} {a b c : ℝ} (hw : w = a • x i + b • x j + c • x k)
    (u : X) : u ⬝ᵥ w = a * (u ⬝ᵥ x i) + b * (u ⬝ᵥ x j) + c * (u ⬝ᵥ x k) := by
  rw [hw, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

lemma RadialCell.maximal {w u v : X} (hw : RadialCell x i j k w) (hu : IsPlane x i j k u)
    (hv : ∀ l, v ⬝ᵥ x l ≤ 1) : v ⬝ᵥ w ≤ u ⬝ᵥ w := by
  obtain ⟨_, a, b, c, ha, hb, hc, e⟩ := hw
  rw [dot_coords e v, dot_coords e u, hu.1, hu.2.1, hu.2.2.1]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hv i) ha)
    (mul_le_mul_of_nonneg_left (hv j) hb)) (mul_le_mul_of_nonneg_left (hv k) hc)

lemma RadialInterior.unique {w : X} {i' j' k' : Fin n}
    (hw : RadialInterior x i j k w) (hw' : RadialCell x i' j' k' w)
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) :
    ({i,j,k} : Finset (Fin n)) = {i',j',k'} := by
  obtain ⟨hf, a,b,c,ha,hb,hc,e⟩ := hw
  have hu := hf.plane_spec hx hQ h4
  have hv := hw'.1.plane_spec hx hQ h4
  let v := plane x i' j' k'
  have he := hw'.maximal hv hu.le_one
  rw [dot_coords e, dot_coords e, hu.1, hu.2.1, hu.2.2.1] at he
  have hi := mul_le_mul_of_nonneg_left (hv.le_one i) ha.le
  have hj := mul_le_mul_of_nonneg_left (hv.le_one j) hb.le
  have hk := mul_le_mul_of_nonneg_left (hv.le_one k) hc.le
  have mem (l : Fin n) (hl : 1 ≤ v ⬝ᵥ x l) : l ∈ ({i',j',k'} : Finset (Fin n)) := by
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact (hv.2.2.2 _ hn.1 hn.2.1 hn.2.2).not_ge hl
  have hmi := mem i (by apply le_of_mul_le_mul_left _ ha; unfold v; linarith)
  have hmj := mem j (by apply le_of_mul_le_mul_left _ hb; unfold v; linarith)
  have hmk := mem k (by apply le_of_mul_le_mul_left _ hc; unfold v; linarith)
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  · simp [hf.1, hf.2.1, hf.2.2.1, hw'.1.1, hw'.1.2.1, hw'.1.2.2.1]

private lemma coord_nonneg {a b c : ℝ} {w u : X}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) (hf : face x i j k)
    (e : w = a • x i + b • x j + c • x k)
    (hu : u ⬝ᵥ w = a + b + c)
    (hmax : ∀ i' j' k', face x i' j' k' → plane x i' j' k' ⬝ᵥ w ≤ u ⬝ᵥ w) : 0 ≤ c := by
  obtain ⟨l, hf', hl⟩ := (hf.edge hx hQ h4).other_face hx hQ h4 k
  have hv := hf'.plane_spec hx hQ h4
  have h := hmax _ _ _ hf'
  rw [hu, dot_coords e, hv.1, hv.2.1] at h
  have hlt := hv.2.2.2 k hf.2.1.symm hf.2.2.1.symm hl.symm
  by_contra! hc
  nlinarith [mul_lt_mul_of_neg_left hlt hc]

theorem radial_cover (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n)
    (h4 : noFour x) (w : X) : ∃ i j k, RadialCell x i j k w := by
  let s := Finset.univ.filter (fun t : Fin n × Fin n × Fin n => face x t.1 t.2.1 t.2.2)
  have hs : s.Nonempty := by
    let i : Fin n := ⟨0, by omega⟩
    obtain ⟨j, hij⟩ := hx.1.exists_edge hn i
    obtain ⟨k, h, _⟩ := hij.other_face hx hQ h4 i
    exact ⟨(i,j,k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨⟨i,j,k⟩, hmem, hm⟩ := s.exists_max_image
    (fun t => plane x t.1 t.2.1 t.2.2 ⬝ᵥ w) hs
  have hf : face x i j k := (Finset.mem_filter.mp hmem).2
  have hmax : ∀ i' j' k', face x i' j' k' → plane x i' j' k' ⬝ᵥ w ≤ plane x i j k ⬝ᵥ w :=
    fun i' j' k' h => hm (i',j',k') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨a,b,c,e⟩ := cone_coordinates (hf.det_ne hx hQ) w
  have hu := hf.plane_spec hx hQ h4
  have he : plane x i j k ⬝ᵥ w = a + b + c := by
    rw [dot_coords e, hu.1, hu.2.1, hu.2.2.1, mul_one, mul_one, mul_one]
  refine ⟨i,j,k,hf,a,b,c,?_,?_,coord_nonneg hx hQ h4 hf e he hmax,e⟩
  · exact coord_nonneg (a := b) (b := c) hx hQ h4 hf.cycle (by rw [e]; abel)
      (by rw [he]; ring) hmax
  · exact coord_nonneg (a := c) (b := a) hx hQ h4 hf.cycle.cycle (by rw [e]; abel)
      (by rw [he]; ring) hmax



lemma sphere.dot_le {u v : X} (hu : sphere u) (hv : sphere v) : u ⬝ᵥ v ≤ 1 := by
  change dot u v ≤ 1
  linarith [chord_sq_sphere hu hv, sq_nonneg (chord u v)]

lemma RadialCell.in_cap {w z : X} {r : ℝ} (h : RadialCell x i j k w)
    (hx : good n x) (hw : sphere w) (hr : 0 ≤ r) (hi : dot z (x i) = r)
    (hj : dot z (x j) = r) (hk : dot z (x k) = r) : r ≤ dot z w := by
  obtain ⟨_,a,b,c,ha,hb,hc,e⟩ := h
  have ht : 1 ≤ a+b+c := by
    calc
      1 = w ⬝ᵥ w := (show w ⬝ᵥ w = 1 from hw).symm
      _ ≤ a*1 + b*1 + c*1 := by
        rw [dot_coords e]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hw.dot_le (hx.1 i)) ha)
          (mul_le_mul_of_nonneg_left (hw.dot_le (hx.1 j)) hb))
          (mul_le_mul_of_nonneg_left (hw.dot_le (hx.1 k)) hc)
      _ = _ := by ring
  change r ≤ z ⬝ᵥ w
  change z ⬝ᵥ x i = r at hi
  change z ⬝ᵥ x j = r at hj
  change z ⬝ᵥ x k = r at hk
  rw [dot_coords e, hi, hj, hk]
  nlinarith

def radialInv (z : X) (r : ℝ) (w : X) : X := (r / (z ⬝ᵥ w)) • w

lemma radialInv_on_plane {z w : X} {r : ℝ} (hp : 0 < z ⬝ᵥ w) :
    z ⬝ᵥ radialInv z r w = r := by
  rw [radialInv, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne']

private lemma cap_slope {w y z : X} {r : ℝ} (hw : sphere w) (hy : sphere y)
    (hz : sphere z) (hyz : r ≤ z ⬝ᵥ y) (hle : z ⬝ᵥ y ≤ z ⬝ᵥ w) :
    (z ⬝ᵥ w - z ⬝ᵥ y)^2 ≤ (2 - 2*r) * chord w y ^ 2 := by
  let v := (z-y) ⨯₃ (w-y)
  have hv : 0 ≤ v ⬝ᵥ v := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcs : ((z-y) ⬝ᵥ (w-y)) ^ 2 ≤ chord z y ^ 2 * chord w y ^ 2 := by
    unfold v at hv
    rw [cross_dot_cross, dotProduct_comm (w-y) (z-y)] at hv
    rw [chord_sq, chord_sq]
    linarith
  have h1 : z ⬝ᵥ w - z ⬝ᵥ y ≤ (z-y) ⬝ᵥ (w-y) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, show y ⬝ᵥ y = 1 from hy]
    linarith [hy.dot_le hw]
  have h2 : chord z y ^ 2 ≤ 2 - 2*r := by
    rw [chord_sq_sphere hz hy]
    change r ≤ dot z y at hyz
    linarith
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hle) h1 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))

private lemma radial_factor {p r : ℝ} (hr : 1/2 < r) (h : r ≤ p) (hp : p ≤ 1) :
    r ≤ r / p ∧ r / p ≤ 1 := by
  have hp' : 0 < p := by linarith
  rw [le_div_iff₀ hp', div_le_iff₀ hp']
  constructor
  · nlinarith
  · linarith

private lemma secant_sq {w y : X} (hw : sphere w) (hy : sphere y) (a b : ℝ) :
    chord (a • w) (b • y) ^ 2 = (a-b)^2 + a*b*chord w y ^ 2 := by
  have hw' : w ⬝ᵥ w = 1 := hw
  have hy' : y ⬝ᵥ y = 1 := hy
  rw [chord_sq, chord_sq_sphere hw hy]
  change _ = (a-b)^2 + a*b*(2 - 2 * (w ⬝ᵥ y))
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hw', hy', dotProduct_comm y w]
  ring

theorem radialInv_metric {w y z : X} {r : ℝ} (hw : sphere w) (hy : sphere y)
    (hz : sphere z) (hr : 1/2 < r) (hp : r ≤ z ⬝ᵥ w) (hq : r ≤ z ⬝ᵥ y) :
    |chord (radialInv z r w) (radialInv z r y) ^ 2 - chord w y ^ 2|
      ≤ 8 * (1-r^2) * chord w y ^ 2 := by
  let p := z ⬝ᵥ w
  let s := z ⬝ᵥ y
  have hr1 := hp.trans (hz.dot_le hw)
  have hp' : 0 < p := by unfold p; linarith
  have hs' : 0 < s := by unfold s; linarith
  have hr' : 0 < r := by linarith
  have hd : (p-s)^2 ≤ (2-2*r)*chord w y^2 := by
    rcases le_total s p with h | h
    · exact cap_slope hw hy hz hq h
    · have he : chord y w ^ 2 = chord w y ^ 2 := by
        rw [chord_sq_sphere hw hy, chord_sq_sphere hy hw]
        change 2 - 2 * (y ⬝ᵥ w) = 2 - 2 * (w ⬝ᵥ y)
        rw [dotProduct_comm]
      rw [← he, show (p-s)^2 = (s-p)^2 by ring]
      exact cap_slope hy hw hz hp h
  obtain ⟨ha,ha'⟩ := radial_factor hr hp (hz.dot_le hw)
  obtain ⟨hb,hb'⟩ := radial_factor hr hq (hz.dot_le hy)
  have hc : r / (p*s) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h : r * r ≤ p*s := mul_le_mul hp hq hr'.le hp'.le
    nlinarith
  have hdiff : (r/p-r/s)^2 ≤ 8 * (1-r^2) * chord w y ^ 2 := by
    calc
      _ = (r/(p*s))^2 * (p-s)^2 := by field_simp; ring
      _ ≤ 2^2 * ((2-2*r) * chord w y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2) hd (sq_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith
  have hab : r^2 ≤ (r/p)*(r/s) := by
    rw [sq]
    exact mul_le_mul ha hb hr'.le (by positivity)
  have hab' : (r/p)*(r/s) ≤ 1 := (mul_le_mul ha' hb' (by positivity) zero_le_one).trans_eq
    (one_mul _)
  have hrr : 0 ≤ 1-r^2 := by nlinarith
  rw [radialInv, radialInv, secant_sq hw hy]
  change |(r/p-r/s)^2 + r/p*(r/s)*chord w y^2 - chord w y^2| ≤ _
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (r/p-r/s), mul_le_mul_of_nonneg_right hab (sq_nonneg (chord w y)),
      mul_nonneg hrr (sq_nonneg (chord w y))]
  · linarith only [hdiff, mul_le_mul_of_nonneg_right hab' (sq_nonneg (chord w y))]


lemma chart_cell_diameter (hx : net q Q n x) (hQ : Q < H n)
    {z y : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h₁ : RadialCell x i j k (invStereo z)) (h₂ : RadialCell x i j k (invStereo y)) :
    H n * ‖z - y‖ ≤ 2 * Q := by
  obtain ⟨u,r,hu,hi,hj,hk,hmax,_⟩ := h₁.1.radius_bound hx
  have hm (l : Fin n) : dot u (x l) ≤ dot u (x i) := (hmax l).trans_eq hi.symm
  have hr : 0 < r := by linarith [hx.support_pos hQ hu hm]
  have ha := h₁.in_cap hx.1 (invStereo_sphere z) hr.le hi hj hk
  have hb := h₂.in_cap hx.1 (invStereo_sphere y) hr.le hi hj hk
  have he := chord_two_sq (invStereo z) (invStereo y) u
  rw [chord_sq_sphere hu (invStereo_sphere z), chord_sq_sphere hu (invStereo_sphere y)] at he
  have hc : chord (invStereo z) (invStereo y) ≤ 2 * chord u (x i) := by
    nlinarith [chord_sq_sphere hu (hx.1.1 i), chord_nonneg u (x i)]
  have hd := (chart_chord_bounds hz hy).1.trans hc
  linarith [hx.support hu hm, mul_le_mul_of_nonneg_left hd (H_nonneg n)]

lemma chart_cell_ball (hx : net q Q n x) (hQ : Q < H n) (hn : 0 < n) :
    ∃ center : Fin n → Fin n → Fin n → ℂ, ∀ i j k z, ‖z‖ ≤ 1 →
      RadialCell x i j k (invStereo z) → z ∈ Metric.closedBall (center i j k) (2*Q/H n) := by
  have h (i j k : Fin n) : ∃ y : ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 →
      RadialCell x i j k (invStereo z) → z ∈ Metric.closedBall y (2*Q/H n) := by
    by_cases he : ∃ y : ℂ, ‖y‖ ≤ 1 ∧ RadialCell x i j k (invStereo y)
    · obtain ⟨y,hy,hy'⟩ := he
      refine ⟨y, fun z hz hz' => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ (H_pos hn), mul_comm]
      exact chart_cell_diameter hx hQ hz hy hz' hy'
    exact ⟨0, fun z hz hz' => False.elim (he ⟨z,hz,hz'⟩)⟩
  choose center hc using h
  exact ⟨center,hc⟩

open MeasureTheory Metric

private theorem ball_sum_bound {ι : Type} [Fintype ι] {D : Set ℂ} (hD : volume D ≠ ⊤)
    {e : ℂ → ℝ} (he : IntegrableOn e D)
    (center : ι → ℂ) (f : ι → ℝ) (hf : ∀ t, 0 ≤ f t) (R A : ℝ)
    (h : ∀ᵐ z ∂volume.restrict D, ∃ t, z ∈ closedBall (center t) R ∧ e z ≤ A + f t) :
    (∫ z in D, e z) ≤ volume.real D * A + volume.real (closedBall (0:ℂ) R) * ∑ t, f t := by
  let g (t : ι) := (closedBall (center t) R).indicator (fun _ => f t)
  have hi (t : ι) : Integrable (g t) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hnn (t : ι) (z : ℂ) : 0 ≤ g t z := Set.indicator_nonneg (fun _ _ => hf t) _
  have hsum : Integrable (fun z => ∑ t, g t z) volume :=
    integrable_finsetSum _ fun t _ => hi t
  have ha : IntegrableOn (fun _ => A) D := integrableOn_const hD
  have hl : (∫ z in D, e z) ≤ ∫ z in D, A + ∑ t, g t z := by
    apply integral_mono_ae he (ha.add hsum.integrableOn)
    filter_upwards [h] with z hz
    obtain ⟨t,ht,hz'⟩ := hz
    have hm := Finset.single_le_sum (s := Finset.univ) (f := fun i => g i z)
      (fun i _ => hnn i z) (Finset.mem_univ t)
    rw [show g t z = f t from Set.indicator_of_mem ht _] at hm
    exact hz'.trans (add_le_add_right hm _)
  rw [integral_add ha hsum.integrableOn, setIntegral_const, smul_eq_mul] at hl
  refine hl.trans (add_le_add le_rfl ?_)
  refine (setIntegral_le_integral hsum (Filter.Eventually.of_forall fun z =>
    Finset.sum_nonneg (fun t _ => hnn t z))).trans ?_
  rw [integral_finsetSum _ (fun t _ => hi t), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  unfold g
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  simp only [Measure.real_def, Complex.volume_closedBall, le_refl]

theorem chart_integral (hx : net q Q n x) (hn : 0 < n) (hQ : Q < H n) (h4 : noFour x)
    (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    {e : ℂ → ℝ} (he : IntegrableOn e (ball 0 1)) {C A : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) 1), ∃ i j k, RadialCell x i j k (invStereo z) ∧
      e z ≤ A + C * (f i j + f j k + f k i)) :
    (∫ z in ball (0:ℂ) 1, e z) ≤ volume.real (ball (0:ℂ) 1) * A +
      volume.real (closedBall (0:ℂ) (2*Q/H n)) *
        (C * (6 * ∑ i, ∑ j, if edge x i j then f i j else 0)) := by
  obtain ⟨u,hu⟩ := chart_cell_ball hx hQ hn
  let F (p : Fin n × Fin n × Fin n) := C * (if face x p.1 p.2.1 p.2.2 then
    f p.1 p.2.1 + f p.2.1 p.2.2 + f p.2.2 p.1 else 0)
  have hF (p) : 0 ≤ F p := by
    apply mul_nonneg hC
    split
    · exact add_nonneg (add_nonneg (hf _ _) (hf _ _)) (hf _ _)
    · exact le_rfl
  have hsum : (∑ p, F p) = C * (6 * ∑ i, ∑ j, if edge x i j then f i j else 0) := by
    rw [← hx.face_sum hQ h4 f]
    simp only [Fintype.sum_prod_type, F, Finset.mul_sum]
  rw [← hsum]
  apply ball_sum_bound measure_ball_lt_top.ne he (fun p => u p.1 p.2.1 p.2.2) F hF
  filter_upwards [h, ae_restrict_mem measurableSet_ball] with z hz hz'
  obtain ⟨i,j,k,hijk,hle⟩ := hz
  have hnorm : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp hz').le
  refine ⟨(i,j,k), hu i j k z hnorm hijk, ?_⟩
  simpa [F, hijk.1] using hle


namespace Tri
open VertexStar

variable (T : Tri x)

def covec (l : Fin n) : X :=
  if l = T.i then x T.j ⨯₃ x T.k else
  if l = T.j then x T.k ⨯₃ x T.i else
  if l = T.k then x T.i ⨯₃ x T.j else 0

def coeff (l : Fin n) (v : X) : ℝ :=
  (T.covec l ⬝ᵥ v) / ((x T.i ⨯₃ x T.j) ⬝ᵥ x T.k)

def cone : Set X := {v | ∀ l, 0 ≤ T.coeff l v}

def height (v : X) := ∑ l, T.coeff l v

def flat (v : X) : ℂ := ∑ l, (T.coeff l v : ℂ) * T.pos l

def onChart (z : ℂ) : ℂ :=
  T.flat (invStereo z) / ((H n : ℂ) * (T.height (invStereo z) : ℂ))

def region : Set ℂ := invStereo ⁻¹' T.cone

lemma coeff_i (v : X) : T.coeff T.i v = ((x T.j ⨯₃ x T.k) ⬝ᵥ v) /
    ((x T.i ⨯₃ x T.j) ⬝ᵥ x T.k) := by simp [coeff, covec]

lemma coeff_j (v : X) : T.coeff T.j v = ((x T.k ⨯₃ x T.i) ⬝ᵥ v) /
    ((x T.i ⨯₃ x T.j) ⬝ᵥ x T.k) := by simp [coeff, covec, T.hf.1.symm]

lemma coeff_k (v : X) : T.coeff T.k v = ((x T.i ⨯₃ x T.j) ⬝ᵥ v) /
    ((x T.i ⨯₃ x T.j) ⬝ᵥ x T.k) := by simp [coeff, covec, T.hf.2.1.symm, T.hf.2.2.1.symm]

lemma coeff_zero {v : X} {l : Fin n} (hl : l ∉ T.verts) : T.coeff l v = 0 := by
  simp only [verts,Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  simp [coeff,covec,hl.1,hl.2.1,hl.2.2]

lemma sum_three {E : Type} [AddCommMonoid E] (f : Fin n → E) (hf : ∀ l, l ∉ T.verts → f l = 0) :
    ∑ l, f l = f T.i + f T.j + f T.k := by
  rw [← Finset.sum_subset (Finset.subset_univ T.verts) (fun l _ hl => hf l hl), verts,
    Finset.sum_insert (by simp [T.hf.1,T.hf.2.1]),
    Finset.sum_insert (by simp [T.hf.2.2.1]), Finset.sum_singleton,add_assoc]

lemma eq_three (v : X) :
    v = T.coeff T.i v • x T.i + T.coeff T.j v • x T.j + T.coeff T.k v • x T.k := by
  have h := expansion (x T.i) (x T.j) (x T.k) v
  unfold D at h
  have e : -((x T.i ⨯₃ x T.k) ⬝ᵥ v) = (x T.k ⨯₃ x T.i) ⬝ᵥ v := by
    rw [← cross_anticomm (x T.i) (x T.k), neg_dotProduct]
  rw [e] at h
  have h' := congrArg (fun y : X => ((x T.i ⨯₃ x T.j) ⬝ᵥ x T.k)⁻¹ • y) h
  simp only [inv_smul_smul₀ T.det.ne', smul_add,smul_smul] at h'
  rw [coeff_i, coeff_j, coeff_k, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  exact h'

lemma expansion_sum (v : X) : ∑ l, T.coeff l v • x l = v := by
  rw [T.sum_three _ (fun l hl => by rw [T.coeff_zero hl, zero_smul])]
  exact (T.eq_three v).symm

private lemma coeff_vertex {l : Fin n} (hl : l ∈ T.verts) (a : Fin n) :
    T.coeff a (x l) = if a = l then 1 else 0 := by
  by_cases ha : a ∈ T.verts
  · simp only [verts,Finset.mem_insert,Finset.mem_singleton] at ha hl
    have ht : D (x T.j) (x T.k) (x T.i) = D (x T.i) (x T.j) (x T.k) := by
      unfold D
      rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
        dotProduct_comm]
    have ht' : D (x T.k) (x T.i) (x T.j) = D (x T.i) (x T.j) (x T.k) := by
      unfold D
      rw [dotProduct_comm, triple_product_permutation, dotProduct_comm]
    unfold D at ht ht'
    rcases ha with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
      simp only [coeff_i,coeff_j,coeff_k,ht,ht',div_self T.det.ne',
        ite_true,ite_false, T.hf.1,T.hf.1.symm,T.hf.2.1,T.hf.2.1.symm,T.hf.2.2.1,T.hf.2.2.1.symm] <;> rw [dotProduct_comm] <;> simp
  · have hne : a ≠ l := fun e => ha (e.symm ▸ hl)
    rw [T.coeff_zero ha, ite_eq_right hne]

lemma coeff_sum {u : Fin n → ℝ} (hu : ∀ l, l ∉ T.verts → u l = 0) (a : Fin n) :
    T.coeff a (∑ l, u l • x l) = u a := by
  have h : T.coeff a (∑ l, u l • x l) = ∑ l, u l * T.coeff a (x l) := by
    unfold coeff
    rw [dotProduct_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_smul, smul_eq_mul, mul_div_assoc]
  rw [h, Finset.sum_eq_single a]
  · by_cases ha : a ∈ T.verts
    · simp [T.coeff_vertex ha]
    · rw [hu a ha, zero_mul]
  · intro l _ hl
    by_cases hmem : l ∈ T.verts
    · simp [T.coeff_vertex hmem, hl.symm]
    · rw [hu l hmem, zero_mul]
  · simp

lemma cone_iff {v : X} : v ∈ T.cone ↔ RadialCell x T.i T.j T.k v := by
  constructor
  · intro hv
    exact ⟨T.hf,_,_,_,hv T.i,hv T.j,hv T.k,T.eq_three v⟩
  · rintro ⟨_,a,b,c,ha,hb,hc,rfl⟩ l
    have hlin : ∀ u v w : ℝ, T.coeff l (u • x T.i + v • x T.j + w • x T.k) =
        u * T.coeff l (x T.i) + v * T.coeff l (x T.j) + w * T.coeff l (x T.k) := by
      intro u v w
      simp only [coeff,dotProduct_add,dotProduct_smul,smul_eq_mul]
      ring
    rw [hlin, T.coeff_vertex (show T.i ∈ T.verts by simp [verts]),
      T.coeff_vertex (show T.j ∈ T.verts by simp [verts]),
      T.coeff_vertex (show T.k ∈ T.verts by simp [verts])]
    exact add_nonneg (add_nonneg (mul_nonneg ha (by split <;> norm_num))
      (mul_nonneg hb (by split <;> norm_num))) (mul_nonneg hc (by split <;> norm_num))

lemma cone_closed : IsClosed T.cone := by
  simp only [cone, Set.ofPred_forall]
  apply isClosed_iInter
  intro l
  apply isClosed_le continuous_const
  unfold coeff dotProduct
  fun_prop

lemma cone_convex : Convex ℝ T.cone := by
  intro v hv w hw a b ha hb _ l
  have h : T.coeff l (a • v + b • w) = a * T.coeff l v + b * T.coeff l w := by
    simp only [coeff,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  rw [h]
  exact add_nonneg (mul_nonneg ha (hv l)) (mul_nonneg hb (hw l))

lemma cone_smul {v : X} (hv : v ∈ T.cone) {a : ℝ} (ha : 0 ≤ a) : a • v ∈ T.cone := by
  intro l
  have h : T.coeff l (a • v) = a * T.coeff l v := by
    rw [coeff,coeff,dotProduct_smul,smul_eq_mul,mul_div_assoc]
  rw [h]
  exact mul_nonneg ha (hv l)

lemma cell_cover (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n)
    (h4 : noFour x) (v : X) : ∃ S : Tri x, v ∈ S.cone := by
  obtain ⟨i,j,k,hf,a,b,c,ha,hb,hc,e⟩ := radial_cover hx hn hQ h4 v
  rcases lt_or_gt_of_ne (hf.det_ne hx hQ) with h | h
  · have h' : 0 < (x i ⨯₃ x k) ⬝ᵥ x j := by
      change 0 < D (x i) (x k) (x j)
      rw [VertexStar.flip]
      exact neg_pos.mpr h
    refine ⟨⟨i,k,j,hf.swap,h'⟩, (cone_iff _).mpr ⟨hf.swap,a,c,b,ha,hc,hb,?_⟩⟩
    change v = a • x i + c • x k + b • x j
    rw [e]; abel
  exact ⟨⟨i,j,k,hf,h⟩,(cone_iff _).mpr ⟨hf,a,b,c,ha,hb,hc,e⟩⟩

lemma height_eq {z : X} {r : ℝ} (hi : dot z (x T.i) = r) (hj : dot z (x T.j) = r)
    (hk : dot z (x T.k) = r) (v : X) : z ⬝ᵥ v = T.height v * r := by
  rw [dot_coords (T.eq_three v),height,T.sum_three _ (fun l hl => T.coeff_zero hl)]
  change _ * dot z (x T.i) + _ * dot z (x T.j) + _ * dot z (x T.k) = _
  rw [hi,hj,hk]
  ring

lemma height_pos (hx : net q Q n x) (hQ : Q < H n) {v : X}
    (hv : v ∈ T.cone) (hs : sphere v) : 0 < T.height v := by
  obtain ⟨z,r,hz,hi,hj,hk,hm,_⟩ := T.hf.radius_bound hx
  have hr : 0 < r := by
    have h := hx.support_pos (i := T.i) hQ hz (fun l => (hm l).trans_eq hi.symm)
    linarith
  have hh : r ≤ z ⬝ᵥ v := (T.cone_iff.mp hv).in_cap hx.1 hs hr.le hi hj hk
  rw [T.height_eq hi hj hk] at hh
  exact pos_of_mul_pos_left (hr.trans_le hh) hr.le

lemma coeff_shared (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (S : Tri x) {v : X} (ht : v ∈ T.cone) (hs : v ∈ S.cone) {l : Fin n}
    (hl : T.coeff l v ≠ 0) : l ∈ S.verts := by
  have hu := T.hf.plane_spec hx hQ h4
  have hw := S.hf.plane_spec hx hQ h4
  have he := (S.cone_iff.mp hs).maximal hw hu.le_one
  let u := plane x T.i T.j T.k
  let w := plane x S.i S.j S.k
  have hT : u ⬝ᵥ v = T.height v := by
    rw [T.height_eq (r := 1) hu.1 hu.2.1 hu.2.2.1, mul_one]
  change u ⬝ᵥ v ≤ w ⬝ᵥ v at he
  rw [hT] at he
  have hS : w ⬝ᵥ v = ∑ i, T.coeff i v * (w ⬝ᵥ x i) := by
    conv_lhs => rhs; rw [← T.expansion_sum v]
    simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul]
  rw [hS] at he
  by_contra hn
  simp only [verts,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  apply (not_lt_of_ge he)
  unfold height
  apply Finset.sum_lt_sum
  · exact fun i _ => mul_le_of_le_one_right (ht i) (hw.le_one i)
  · exact ⟨l,Finset.mem_univ _,mul_lt_of_lt_one_right
      ((ht l).lt_of_ne hl.symm) (hw.2.2.2 l hn.1 hn.2.1 hn.2.2)⟩

lemma coeff_overlap (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (S : Tri x) {v : X} (ht : v ∈ T.cone) (hs : v ∈ S.cone) (l : Fin n) :
    T.coeff l v = S.coeff l v := by
  have h := T.coeff_sum (u := fun a => S.coeff a v)
    (fun a ha => Classical.byContradiction fun h' => ha (S.coeff_shared hx hQ h4 T hs ht h')) l
  rwa [S.expansion_sum] at h

end Tri

lemma invStereo_smooth : Differentiable ℝ invStereo := by
  have hl : Differentiable ℝ lam := by
    unfold lam
    simp only [Complex.sq_norm, Complex.normSq_apply]
    have hpos (z : ℂ) : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hd : Differentiable ℝ (fun z : ℂ => 1 + (z.re*z.re + z.im*z.im)) := by fun_prop
    have hf : Differentiable ℝ (fun _ : ℂ => (2:ℝ)) := differentiable_const _
    simp only [div_eq_mul_inv]
    exact hf.mul (hd.inv hpos)
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [invStereo] <;> fun_prop

lemma Tri.region_closed (T : Tri x) : IsClosed T.region :=
  T.cone_closed.preimage invStereo_smooth.continuous

def capAxis (c : ℂ) (r : ℝ) : X := ![2*c.re, 2*c.im, 1 - ‖c‖^2 + r^2]

def cap (c : ℂ) (r : ℝ) : Set X := {v | ∀ u, sphere u →
  (1 + ‖c‖^2 - r^2) * (u ⬝ᵥ v) < capAxis c r ⬝ᵥ v}

lemma cap_convex (c : ℂ) (r : ℝ) : Convex ℝ (cap c r) := by
  intro v hv y hy a b ha hb hab u hu
  have h1 := hv u hu
  have h2 := hy u hu
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · have h' : 0 < b := by linarith
    linarith [mul_lt_mul_of_pos_left h2 h',mul_le_mul_of_nonneg_left h1.le ha]
  linarith [mul_lt_mul_of_pos_left h1 h,mul_le_mul_of_nonneg_left h2.le hb]

lemma cap_ne_zero {c : ℂ} {r : ℝ} {v : X} (hv : v ∈ cap c r) : v ≠ 0 := by
  rintro rfl
  simpa using hv (invStereo c) (invStereo_sphere _)

lemma cap_smul {c : ℂ} {r a : ℝ} {v : X} (hv : v ∈ cap c r) (ha : 0 < a) : a • v ∈ cap c r := by
  intro u hu
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
  exact mul_lt_mul_of_pos_left (hv u hu) ha

lemma cap_unit {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {v : X} (hv : sphere v) :
    v ∈ cap c r ↔ 1 + ‖c‖^2 - r^2 < capAxis c r ⬝ᵥ v := by
  have he : v ⬝ᵥ v = 1 := hv
  constructor
  · intro h
    simpa [he] using h v hv
  · intro h u hu
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by nlinarith [sq_nonneg ‖c‖]) (hu.dot_le hv)) h

lemma invStereo_cap {c z : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    invStereo z ∈ cap c r ↔ z ∈ ball c r := by
  rw [cap_unit hr hr' (invStereo_sphere z), mem_ball, dist_eq_norm,
    ← sq_lt_sq₀ (norm_nonneg _) hr.le]
  have h : capAxis c r ⬝ᵥ invStereo z - (1 + ‖c‖^2 - r^2) = lam z * (r^2 - ‖z-c‖^2) := by
    have hh : lam z * (1 + ‖z‖^2) = 2 := div_mul_cancel₀ _ (by positivity)
    simp [capAxis, invStereo, dotProduct, Fin.sum_univ_succ,
      Complex.sq_norm, Complex.normSq_apply]
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    linear_combination hh
  rw [← sub_pos, h, mul_pos_iff_of_pos_left (lam_pos z),sub_pos]

lemma cap_stereo {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {v : X} (hv : sphere v) (h : v ∈ cap c r) : stereo v ∈ ball c r := by
  have hh : 0 < 1 + v 2 := by
    by_contra! hn
    have hh' := (cap_unit hr hr' hv).mp h
    simp [sphere,dot,Fin.sum_univ_succ] at hv
    have h2 : v 2 = -1 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith
    simp [capAxis,dotProduct,Fin.sum_univ_succ,h0,h1,h2] at hh'
    linarith
  rwa [← invStereo_cap hr hr', invStereo_stereo hv hh]


section StereoTangent
open VertexStar

def tangent (z v : ℂ) : X :=
  let d := z.re*v.re + z.im*v.im
  ![lam z * (v.re - d * (lam z * z.re)), lam z * (v.im - d * (lam z * z.im)),
    -lam z ^ 2 * d]

lemma invStereo_line (z v : ℂ) :
    HasLineDerivAt ℝ invStereo (tangent z v) z v := by
  have hx : HasDerivAt (fun t : ℝ => (z + t • v).re) v.re 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.re).const_add z.re
  have hy : HasDerivAt (fun t : ℝ => (z + t • v).im) v.im 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.im).const_add z.im
  let d := z.re*v.re + z.im*v.im
  have hr : HasDerivAt (fun t : ℝ => 1 + ‖z + t • v‖^2) (2*d) 0 := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    convert (((hx.mul hx).add (hy.mul hy)).const_add 1) using 1
    simp [d]
    ring
  have hl : HasDerivAt (fun t : ℝ => lam (z+t • v)) (-lam z^2*d) 0 := by
    have h₀ : 1 + ‖z + (0:ℝ) • v‖^2 ≠ 0 := by positivity
    unfold lam
    convert (hasDerivAt_const (0:ℝ) (2:ℝ)).div hr h₀ using 1
    simp only [zero_smul, add_zero]
    field_simp
    ring
  unfold HasLineDerivAt
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert hl.mul hx using 1
    · rfl
    simp [tangent,d]
    ring
  · convert hl.mul hy using 1
    · rfl
    simp [tangent,d]
    ring
  · exact hl.sub_const 1

lemma lam_identity (z : ℂ) : lam z * (1 + z.re*z.re + z.im*z.im) = 2 := by
  rw [add_assoc, ← Complex.normSq_apply, ← Complex.sq_norm, lam, div_mul_cancel₀ _ (by positivity)]

lemma tangent_orth (z v : ℂ) : invStereo z ⬝ᵥ tangent z v = 0 := by
  simp [invStereo,tangent,dotProduct,Fin.sum_univ_succ]
  linear_combination -lam z^2 * (z.re*v.re + z.im*v.im) * lam_identity z

lemma tangent_norm (z v : ℂ) :
    tangent z v ⬝ᵥ tangent z v = lam z ^ 2 * ‖v‖ ^ 2 := by
  simp [tangent,dotProduct,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
  linear_combination lam z^3 * (z.re*v.re + z.im*v.im)^2 * lam_identity z

lemma tangent_oriented (z : ℂ) :
    0 < D (tangent z 1) (tangent z Complex.I) (invStereo z) := by
  have h : D (tangent z 1) (tangent z Complex.I) (invStereo z) = lam z ^ 2 := by
    simp [D,tangent,invStereo,dotProduct,cross_apply,Fin.sum_univ_succ]
    linear_combination lam z^2 * lam_identity z
  rw [h]
  exact pow_pos (lam_pos _) _

private lemma cross_cauchy (u v : X) : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  have h : 0 ≤ (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [cross_dot_cross,dotProduct_comm v u] at h
  linarith

lemma projection_metric {u w v : X} (hu : sphere u) (hw : sphere w) (hv : w ⬝ᵥ v = 0)
    {r : ℝ} (hr : 1/2 < r) (hrw : r ≤ u ⬝ᵥ w) :
    let y := (r/(u ⬝ᵥ w)) • (v - ((u ⬝ᵥ v)/(u ⬝ᵥ w)) • w)
    |y ⬝ᵥ y - v ⬝ᵥ v| ≤ 8 * (1-r^2) * (v ⬝ᵥ v) := by
  let p := u ⬝ᵥ w
  let m := r/p
  let a := (u ⬝ᵥ v)/p
  let y := m • (v - a • w)
  change |y ⬝ᵥ y - v ⬝ᵥ v| ≤ _
  have hww : w ⬝ᵥ w = 1 := hw
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hp : 1/2 < p := hr.trans_le hrw
  have hpos : 0 < p := by linarith
  have hp₁ : p ≤ 1 := hu.dot_le hw
  have hr₁ : r ≤ 1 := hrw.trans hp₁
  have hr₂ : 0 ≤ 1 - r^2 := by nlinarith
  have hm : r ≤ m ∧ m ≤ 1 := radial_factor hr hrw hp₁
  have hm₁ : r^2 ≤ m^2 := pow_le_pow_left₀ (by linarith) hm.1 _
  have hm₂ : m^2 ≤ 1 := by nlinarith [hm.1,hm.2]
  have he : y ⬝ᵥ y = m^2 * (v ⬝ᵥ v + a^2) := by
    unfold y
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,sub_dotProduct,dotProduct_sub,
      hww,hv,dotProduct_comm v w]
    ring
  have ha : a^2 ≤ 8*(1-r^2)*(v ⬝ᵥ v) := by
    have h := cross_cauchy (u-w) v
    rw [sub_dotProduct u w v,hv,sub_zero,← chord_sq,chord_sq_sphere hu hw] at h
    change (u ⬝ᵥ v)^2 ≤ (2-2*p)*(v ⬝ᵥ v) at h
    have h1 : 2 - 2*p ≤ 8*(1-r^2)*p^2 := by
      change r ≤ p at hrw
      nlinarith [mul_nonneg hr₂ (show 0 ≤ p^2-1/4 by nlinarith)]
    unfold a
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith only [h,mul_le_mul_of_nonneg_right h1 hvv]
  rw [he]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hm₁ hvv, mul_nonneg hr₂ hvv,
      mul_nonneg (sq_nonneg m) (sq_nonneg a)]
  · linarith only [ha, mul_le_mul_of_nonneg_right hm₂ (add_nonneg hvv (sq_nonneg a))]

end StereoTangent


namespace Tri
open VertexStar

variable (T : Tri x)

def hL : X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := T.height
    map_add' := by
      intro v w
      simp only [height,coeff,dotProduct_add,add_div,Finset.sum_add_distrib]
    map_smul' := by
      intro a v
      simp only [height,coeff,dotProduct_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
        mul_div_assoc]
  }

def fL : X →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := T.flat
    map_add' := by
      intro v w
      simp only [flat,coeff,dotProduct_add,add_div,Complex.ofReal_add,add_mul,
        Finset.sum_add_distrib]
    map_smul' := by
      intro a v
      simp only [flat,coeff,dotProduct_smul,smul_eq_mul,RingHom.id_apply,Complex.real_smul,
        Finset.mul_sum,mul_div_assoc,Complex.ofReal_mul,mul_assoc]
  }

lemma hL_apply (v : X) : T.hL v = T.height v := rfl
lemma fL_apply (v : X) : T.fL v = T.flat v := rfl

lemma flat_three (v : X) :
    T.flat v = (T.coeff T.j v : ℂ) + (T.coeff T.k v : ℂ) * ζ := by
  rw [flat, T.sum_three _ (fun l hl => by rw [T.coeff_zero hl]; simp)]
  simp [pos,T.hf.1.symm,T.hf.2.1.symm,T.hf.2.2.1.symm]

lemma height_three (v : X) :
    T.height v = T.coeff T.i v + T.coeff T.j v + T.coeff T.k v := by
  rw [height,T.sum_three _ (fun l hl => T.coeff_zero hl)]

def pull (w : X) : X := (T.height w)⁻¹ • w

def pullD (w v : X) : X :=
  (T.height w)⁻¹ • (v - (T.height v / T.height w) • w)

lemma onChart_eq (z : ℂ) : T.onChart z = T.fL (T.pull (invStereo z)) / (H n : ℂ) := by
  rw [onChart,pull,map_smul,Complex.real_smul,fL_apply,Complex.ofReal_inv]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma onChart_diff {z : ℂ} (h : 0 < T.height (invStereo z)) :
    DifferentiableAt ℝ T.onChart z := by
  have hi := invStereo_smooth z
  have hh : DifferentiableAt ℝ (fun y => T.height (invStereo y)) z :=
    T.hL.differentiableAt.comp z hi
  have hu : DifferentiableAt ℝ (fun y => T.pull (invStereo y)) z :=
    (hh.inv h.ne').smul hi
  rw [show T.onChart = fun y => T.fL (T.pull (invStereo y)) / (H n : ℂ)
    from funext T.onChart_eq]
  simp_rw [div_eq_mul_inv]
  exact (T.fL.differentiableAt.comp z hu).mul_const _

lemma onChart_deriv {z : ℂ} (h : 0 < T.height (invStereo z)) (v : ℂ) :
    fderiv ℝ T.onChart z v = T.flat (T.pullD (invStereo z) (tangent z v)) / (H n : ℂ) := by
  let f := fun t : ℝ => invStereo (z + t • v)
  have hf : HasDerivAt f (tangent z v) 0 := invStereo_line z v
  have hf₀ : f 0 = invStereo z := by simp [f]
  have hh := T.hL.hasFDerivAt.comp_hasDerivAt 0 hf
  have hp : (T.hL ∘ f) 0 ≠ 0 := by rw [Function.comp_apply,hf₀]; exact h.ne'
  have hd : HasDerivAt (fun t => T.pull (f t)) (T.pullD (invStereo z) (tangent z v)) 0 := by
    have he := (hh.inv hp).smul hf
    simp only [Pi.inv_apply, Function.comp_apply, hf₀, hL_apply] at he
    have eq : T.pullD (invStereo z) (tangent z v) =
        (T.height (invStereo z))⁻¹ • tangent z v +
        (-T.height (tangent z v) / T.height (invStereo z)^2) • invStereo z := by
      rw [pullD,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
      congr 2
      ring
    rw [eq]
    exact he
  have he : HasLineDerivAt ℝ T.onChart
      (T.flat (T.pullD (invStereo z) (tangent z v)) / (H n : ℂ)) z v := by
    unfold HasLineDerivAt
    simp_rw [T.onChart_eq]
    exact (T.fL.hasFDerivAt.comp_hasDerivAt 0 hd).div_const _
  exact ((T.onChart_diff h).hasFDerivAt.hasLineDerivAt v).unique he

lemma height_pull {w : X} (h : 0 < T.height w) : T.height (T.pull w) = 1 := by
  change T.hL (T.pull w) = 1
  rw [pull,map_smul,smul_eq_mul,hL_apply, inv_mul_cancel₀ h.ne']

lemma height_pullD {w : X} (h : 0 < T.height w) (v : X) : T.height (T.pullD w v) = 0 := by
  change T.hL (T.pullD w v) = 0
  rw [pullD,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,hL_apply,hL_apply,
    div_mul_cancel₀ _ h.ne',sub_self,mul_zero]

lemma affine_flat (hx : net q Q n x) (hq : 0 < q) (hQ : Q < H n) (h4 : noFour x)
    {v : X} (hv : T.height v = 0) :
    ‖T.flat v‖^2 ≤ affineBound q Q * (H n^2 * (v ⬝ᵥ v)) ∧
    |‖T.flat v‖^2 - H n^2*(v ⬝ᵥ v)|^2 ≤
      affineErrorBound q Q * faceStrain x T.j T.k T.i * (H n^2*(v ⬝ᵥ v))^2 := by
  have he := T.eq_three v
  rw [T.height_three] at hv
  have eq : T.coeff T.j v • (x T.j - x T.i) + T.coeff T.k v • (x T.k - x T.i) = v := by
    have he' : T.coeff T.i v = -T.coeff T.j v - T.coeff T.k v := by linarith
    rw [he',sub_smul, neg_smul] at he
    rw [smul_sub,smul_sub]
    exact (by abel :
      T.coeff T.j v • x T.j - T.coeff T.j v • x T.i +
      (T.coeff T.k v • x T.k - T.coeff T.k v • x T.i) =
      -(T.coeff T.j v • x T.i) - T.coeff T.k v • x T.i +
      T.coeff T.j v • x T.j + T.coeff T.k v • x T.k).trans he.symm
  have ha := T.hf.cycle.affine_metric hx hq hQ h4 (T.coeff T.j v) (T.coeff T.k v)
  dsimp only at ha
  rw [eq] at ha
  rw [flat_three,ζ_norm]
  exact ha

lemma pullD_orientation {w v u : X} (hh : 0 < T.height w) (h : 0 < D v u w) :
    0 < D (T.pullD w v) (T.pullD w u) w := by
  have e : D (T.pullD w v) (T.pullD w u) w = (T.height w)⁻¹ ^ 2 * D v u w := by
    simp only [pullD,D,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,
      cross_self, sub_zero,smul_zero,smul_dotProduct,smul_eq_mul, sub_dotProduct]
    rw [dotProduct_comm (w ⨯₃ u),dot_self_cross,dotProduct_comm (v ⨯₃ w),dot_cross_self]
    ring
  rw [e]
  positivity

lemma flat_orientation {w v u : X} (hh : 0 < T.height w)
    (hv : T.height v = 0) (hu : T.height u = 0) (h : 0 < D v u w) :
    0 < (T.flat v).re * (T.flat u).im - (T.flat v).im * (T.flat u).re := by
  have hd := det_coords (x T.i) (x T.j) (x T.k) (T.coeff T.i v) (T.coeff T.j v)
    (T.coeff T.k v) (T.coeff T.i u) (T.coeff T.j u) (T.coeff T.k u)
    (T.coeff T.i w) (T.coeff T.j w) (T.coeff T.k w)
  rw [← T.eq_three v, ← T.eq_three u, ← T.eq_three w] at hd
  have he : D v u w = D (x T.i) (x T.j) (x T.k) * (T.height w *
      (T.coeff T.j v * T.coeff T.k u - T.coeff T.k v * T.coeff T.j u)) := by
    rw [hd,T.height_three]
    rw [T.height_three] at hv hu
    rw [show T.coeff T.i v = -T.coeff T.j v - T.coeff T.k v by linarith,
        show T.coeff T.i u = -T.coeff T.j u - T.coeff T.k u by linarith]
    ring
  rw [he] at h
  have hp := pos_of_mul_pos_right (pos_of_mul_pos_right h T.det.le) hh.le
  rw [flat_three,flat_three,ζ_det]
  exact mul_pos (by positivity) hp

lemma onChart_orientation {z : ℂ} (hh : 0 < T.height (invStereo z)) :
    let L := fderiv ℝ T.onChart z
    0 ≤ (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  have hd := T.pullD_orientation hh (tangent_oriented z)
  have he := T.flat_orientation hh (T.height_pullD hh _) (T.height_pullD hh _) hd
  dsimp only
  rw [T.onChart_deriv hh, T.onChart_deriv hh]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im]
  rw [div_mul_div_comm,div_mul_div_comm, ← sub_div]
  exact div_nonneg he.le (mul_self_nonneg _)

end Tri

theorem metric_error {a K S Q V F W Y d : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ K) (hs : 0 ≤ S) (hV : 0 ≤ V)
    (hW : 0 ≤ W) (hY : 0 ≤ Y) (hw : W ≤ 4*V)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd2 : d ≤ Q^2 * a^2)
    (hp : |Y-W| ≤ 8*d*W) (hf : |F-Y|^2 ≤ K*S*Y^2) :
    |F-W|^2 ≤ (2592*K + 2048*Q^4)*(a^4+S)*V^2 := by
  have hy : Y ≤ 36*V := by
    linarith only [le_abs_self (Y-W), hp, mul_le_mul_of_nonneg_right hd1 hW, hw]
  have hu : |Y-W| ≤ 32*Q^2*a^2*V := by
    calc
      _ ≤ 8*d*W := hp
      _ ≤ 8*d*(4*V) := mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) hd)
      _ ≤ 8*(Q^2*a^2)*(4*V) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by norm_num))
          (mul_nonneg (by norm_num) hV)
      _ = _ := by ring
  have hb : (Y-W)^2 ≤ (32*Q^2*a^2*V)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have hc : (F-Y)^2 ≤ K*S*(36*V)^2 := by
    rw [← sq_abs]
    exact hf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hy _) (mul_nonneg hk hs))
  rw [sq_abs]
  linarith only [hc, hb, sq_nonneg (F-Y-(Y-W)),
    mul_nonneg (mul_nonneg hk (pow_nonneg ha 4)) (sq_nonneg V),
    mul_nonneg (mul_nonneg (show 0 ≤ Q^4 by positivity) hs) (sq_nonneg V)]


namespace Tri
variable (T : Tri x)

lemma affine_pull (hx : net q Q n x) (hq : 0 < q) (hQ : Q < H n) (h4 : noFour x)
    (hn : 0 < n) {v : X} (hv : T.height v = 0) :
    ‖T.flat v / (H n : ℂ)‖^2 ≤ affineBound q Q * (v ⬝ᵥ v) ∧
    |‖T.flat v / (H n : ℂ)‖^2 - v ⬝ᵥ v|^2 ≤
      affineErrorBound q Q * faceStrain x T.j T.k T.i * (v ⬝ᵥ v)^2 := by
  have h := H_pos hn
  obtain ⟨h1,h2⟩ := T.affine_flat hx hq hQ h4 hv
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_pow,sq_abs]
  rw [sq_abs] at h2
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  · rw [div_sub' (by positivity),div_pow,div_le_iff₀ (by positivity)]
    linarith only [h2]

lemma pull_eq {u w : X} {r : ℝ} (hi : dot u (x T.i) = r)
    (hj : dot u (x T.j) = r) (hk : dot u (x T.k) = r) (hr : 0 < r) :
    T.pull w = radialInv u r w := by
  rw [radialInv,T.height_eq hi hj hk,pull,div_mul_eq_div_div_swap,div_self hr.ne',one_div]
  
lemma pullD_eq {u w : X} {r : ℝ} (hi : dot u (x T.i) = r)
    (hj : dot u (x T.j) = r) (hk : dot u (x T.k) = r) (hr : 0 < r) (v : X) :
    T.pullD w v = (r/(u ⬝ᵥ w)) • (v - ((u ⬝ᵥ v)/(u ⬝ᵥ w)) • w) := by
  rw [pullD,T.height_eq hi hj hk,T.height_eq hi hj hk,
    mul_div_mul_right _ _ hr.ne',div_mul_eq_div_div_swap,div_self hr.ne',one_div]

lemma height_diff {v w : X} (hv : 0 < T.height v) (hw : 0 < T.height w) :
    T.height (T.pull v - T.pull w) = 0 := by
  rw [← hL_apply,map_sub,hL_apply,hL_apply,T.height_pull hv,T.height_pull hw,sub_self]

lemma chart_lipschitz (hx : net q Q n x) (hq : 0 < q) (hQ' : 0 < Q)
    (hQ : Q < H n) (h4 : noFour x) (hn : 0 < n) {z y : ℂ}
    (hz : z ∈ T.region) (hy : y ∈ T.region) (hzn : ‖z‖ ≤ 1) (hyn : ‖y‖ ≤ 1) :
    dist (T.onChart z) (T.onChart y) ≤ Real.sqrt (36 * affineBound q Q) * dist z y := by
  have hw := invStereo_sphere z
  have hw' := invStereo_sphere y
  have hv := T.height_pos hx hQ hz hw
  have hv' := T.height_pos hx hQ hy hw'
  obtain ⟨u,r,hu,hi,hj,hk,hm,hd,_⟩ := T.hf.radius_bound hx
  have hr : 1/2 < r := (hx.support_pos (i := T.i) hQ hu
    (fun l => (hm l).trans_eq hi.symm)).trans_eq hi
  have hr' : 0 < r := by linarith
  have h1 := (T.cone_iff.mp hz).in_cap hx.1 hw hr'.le hi hj hk
  have h2 := (T.cone_iff.mp hy).in_cap hx.1 hw' hr'.le hi hj hk
  have hpr := radialInv_metric hw hw' hu hr h1 h2
  have hrad : chord (T.pull (invStereo z)) (T.pull (invStereo y)) ^ 2 ≤ 36 * ‖z-y‖ ^ 2 := by
    rw [T.pull_eq hi hj hk hr', T.pull_eq hi hj hk hr']
    have hle := pow_le_pow_left₀ (chord_nonneg _ _) (chart_chord_bounds hzn hyn).2 2
    linarith only [(abs_le.mp hpr).2,hle,
      mul_nonneg (sq_nonneg r) (sq_nonneg (chord (invStereo z) (invStereo y)))]
  have hap := (T.affine_pull hx hq hQ h4 hn (T.height_diff hv hv')).1
  have hab := affineBound_pos hq hQ'
  rw [dist_eq_norm,dist_eq_norm,onChart_eq,onChart_eq,← sub_div,← map_sub,fL_apply]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  rw [chord_sq] at hrad
  exact hap.trans ((mul_le_mul_of_nonneg_left hrad hab.le).trans_eq (by ring))

def metricFactor (q Q : ℝ) := 2592 * affineErrorBound q Q + 2048 * Q^4

lemma metricFactor_pos (hq : 0 < q) (hQ : 0 < Q) : 0 < metricFactor q Q := by
  have := affineErrorBound_pos hq hQ
  unfold metricFactor
  positivity

lemma chart_metric (hx : net q Q n x) (hq : 0 < q) (hQ' : 0 < Q)
    (hQ : Q < H n) (h4 : noFour x) (hn : 0 < n) {z : ℂ} (hz : z ∈ T.region) (v : ℂ) :
    let L := fderiv ℝ T.onChart z v
    ‖L‖^2 ≤ 36 * affineBound q Q * ‖v‖^2 ∧
    |‖L‖^2 - lam z^2 * ‖v‖^2|^2 ≤
      metricFactor q Q * ((1 / H n)^4 + faceStrain x T.j T.k T.i) * (‖v‖^2)^2 := by
  have hw := invStereo_sphere z
  have hv := T.height_pos hx hQ hz hw
  obtain ⟨u,r,hu,hi,hj,hk,hm,hd,hR,_⟩ := T.hf.radius_bound hx
  have hr : 1/2 < r := (hx.support_pos (i := T.i) hQ hu
    (fun l => (hm l).trans_eq hi.symm)).trans_eq hi
  have hr' : 0 < r := by linarith
  have hu' := (T.cone_iff.mp hz).in_cap hx.1 hw hr'.le hi hj hk
  have hpr := projection_metric hu hw (tangent_orth z v) hr hu'
  dsimp only at hpr
  rw [← T.pullD_eq hi hj hk hr', tangent_norm] at hpr
  let Y := T.pullD (invStereo z) (tangent z v)
  have hy : 0 ≤ Y ⬝ᵥ Y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht : lam z^2 * ‖v‖^2 ≤ 4 * ‖v‖^2 :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (lam_pos z).le (lam_le_two z) 2).trans_eq
      (by norm_num)) (sq_nonneg _)
  have hsmall : 1 - r^2 ≤ Q^2 * (1/H n)^2 := by
    have h := H_pos hn
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact hR
  obtain ⟨hA,hB⟩ := T.affine_pull hx hq hQ h4 hn (T.height_pullD hv (tangent z v))
  dsimp only
  rw [T.onChart_deriv hv]
  constructor
  · have ha := affineBound_pos hq hQ'
    have hle : Y ⬝ᵥ Y ≤ 36 * ‖v‖^2 := by
      unfold Y
      linarith only [(abs_le.mp hpr).2,ht,mul_nonneg (sq_nonneg r)
        (show 0 ≤ lam z^2*‖v‖^2 by positivity)]
    exact hA.trans ((mul_le_mul_of_nonneg_left hle ha.le).trans_eq (by ring))
  · exact metric_error (by have := H_pos hn; positivity)
      (affineErrorBound_pos hq hQ').le (faceStrain_nonneg _ _ _ _) (sq_nonneg _)
      (by positivity) hy ht hd (by nlinarith [sq_nonneg r]) hsmall hpr hB

end Tri

end GeoCD
end

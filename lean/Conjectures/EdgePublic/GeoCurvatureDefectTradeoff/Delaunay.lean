import Mathlib

noncomputable section
namespace GeoCD

abbrev X := Fin 3 → ℝ

def dot (x y : X) := ∑ i, x i * y i

def sphere (x : X) := dot x x = 1

def chord (x y : X) := Real.sqrt (∑ i, (x i - y i)^2)

def good (n : ℕ) (x : Fin n → X) := (∀ i, sphere (x i)) ∧ Function.Injective x

def H (n : ℕ) := Real.sqrt ((Real.sqrt 3 / 2) * (n : ℝ) / (4 * Real.pi))

def edge {n : ℕ} (x : Fin n → X) (i j : Fin n) :=
  i ≠ j ∧ ∃ z : X, sphere z ∧ dot z (x i) = dot z (x j) ∧
    ∀ k, k ≠ i → k ≠ j → dot z (x k) < dot z (x i)

def net (q Q : ℝ) (n : ℕ) (x : Fin n → X) :=
  good n x ∧ (∀ i j, i ≠ j → q ≤ H n * chord (x i) (x j)) ∧
    (∀ z, sphere z → ∃ i, H n * chord z (x i) ≤ Q)

def noFour {n : ℕ} (x : Fin n → X) : Prop := by
  classical
  exact ∀ z, sphere z →
    (Finset.univ.filter (fun i => ∀ j, dot z (x j) ≤ dot z (x i))).card ≤ 3

variable {n : ℕ} {x : Fin n → X} {q Q : ℝ} {i j k : Fin n}

def face (x : Fin n → X) (i j k : Fin n) :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ z : X, sphere z ∧ dot z (x i) = dot z (x j) ∧
    dot z (x i) = dot z (x k) ∧ ∀ l, dot z (x l) ≤ dot z (x i)

lemma H_nonneg (n : ℕ) : 0 ≤ H n := Real.sqrt_nonneg _

lemma H_pos (hn : 0 < n) : 0 < H n := by unfold H; positivity

lemma H_large (K : ℝ) : ∃ N : ℕ, ∀ n ≥ N, K < H n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K^2 * (4 * Real.pi) / (Real.sqrt 3 / 2))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN.trans_le (Nat.cast_le.mpr hn)
  rw [div_lt_iff₀ (by positivity)] at h
  unfold H
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ (by positivity), mul_comm (Real.sqrt 3 / 2)]
  exact h

lemma chord_nonneg (a b : X) : 0 ≤ chord a b := Real.sqrt_nonneg _

lemma chord_sq (a b : X) : chord a b ^ 2 = (a-b) ⬝ᵥ (a-b) := by
  unfold chord
  rw [Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg _)]
  simp only [dotProduct, Pi.sub_apply, sq]

lemma chord_sq_sphere {a b : X} (ha : sphere a) (hb : sphere b) :
    chord a b ^ 2 = 2 - 2 * dot a b := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  rw [chord_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, hb, dotProduct_comm b a]
  change _ = 2 - 2 * (a ⬝ᵥ b)
  ring

lemma dot_pos {a : X} (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg (a l))
  exact fun h => ha (dotProduct_self_eq_zero.mp h.symm)

lemma dot_lt_one {a b : X} (ha : sphere a) (hb : sphere b) (hab : a ≠ b) :
    dot a b < 1 := by
  have hs := chord_sq_sphere ha hb
  rw [chord_sq] at hs
  linarith [dot_pos (sub_ne_zero.mpr hab)]

lemma chord_two_sq (a b z : X) :
    chord a b ^ 2 ≤ 2 * (chord z a ^ 2 + chord z b ^ 2) := by
  rw [chord_sq, chord_sq, chord_sq, dotProduct, dotProduct, dotProduct,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (2 * z l - a l - b l)]

lemma net.support (hx : net q Q n x) {z : X} (hz : sphere z)
    (hi : ∀ l, dot z (x l) ≤ dot z (x i)) :
    H n * chord z (x i) ≤ Q := by
  obtain ⟨l, hl⟩ := hx.2.2 z hz
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (H_nonneg n)) hl
  nlinarith [hi l, chord_sq_sphere hz (hx.1.1 i), chord_sq_sphere hz (hx.1.1 l),
    chord_nonneg z (x l), chord_nonneg z (x i)]

lemma net.support_pos (hx : net q Q n x) (hQ : Q < H n)
    {z : X} (hz : sphere z) (hi : ∀ l, dot z (x l) ≤ dot z (x i)) :
    1 / 2 < dot z (x i) := by
  have h := (hx.support hz hi).trans_lt hQ
  have h' : chord z (x i) < 1 :=
    lt_of_mul_lt_mul_left (by simpa using h : H n * chord z (x i) < H n * 1) (H_nonneg n)
  nlinarith [chord_sq_sphere hz (hx.1.1 i), chord_nonneg z (x i)]

lemma edge.symm (he : edge x i j) : edge x j i := by
  obtain ⟨hne, z, hz, h, hs⟩ := he
  exact ⟨hne.symm, z, hz, h.symm, fun l hlj hli => (hs l hli hlj).trans_eq h⟩

lemma edge.bounds (he : edge x i j) (hx : net q Q n x) :
    q ≤ H n * chord (x i) (x j) ∧ H n * chord (x i) (x j) ≤ 2 * Q := by
  refine ⟨hx.2.1 i j he.1, ?_⟩
  obtain ⟨_, z, hz, hij, hs⟩ := he
  have hi := hx.support (i := i) hz (fun l => by
    by_cases li : l = i
    · exact le_of_eq (by rw [li])
    by_cases lj : l = j
    · exact le_of_eq (by rw [lj, hij])
    exact (hs l li lj).le)
  have hu : chord (x i) (x j) ≤ 2 * chord z (x i) := by
    nlinarith [chord_two_sq (x i) (x j) z, chord_sq_sphere hz (hx.1.1 i),
      chord_sq_sphere hz (hx.1.1 j), chord_nonneg z (x i)]
  linarith [mul_le_mul_of_nonneg_left hu (H_nonneg n)]

open scoped Matrix

lemma unit_scale {v : X} (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ sphere (t • v) := by
  have hp := dot_pos hv
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹, by positivity, ?_⟩
  unfold sphere
  change (_ • v) ⬝ᵥ (_ • v) = 1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma net.positive (hx : net q Q n x) (hQ : Q < H n) {u : X} (hu : u ≠ 0) :
    ∃ l, 0 < u ⬝ᵥ (x l) := by
  obtain ⟨t, ht, hz⟩ := unit_scale hu
  obtain ⟨l, hl⟩ := hx.2.2 _ hz
  refine ⟨l, ?_⟩
  have h : chord (t • u) (x l) < 1 :=
    lt_of_mul_lt_mul_left (by simpa using hl.trans_lt hQ :
      H n * chord (t • u) (x l) < H n * 1) (H_nonneg n)
  have h' := chord_sq_sphere hz (hx.1.1 l)
  change _ = 2 - 2 * ((t • u) ⬝ᵥ (x l)) at h'
  rw [smul_dotProduct, smul_eq_mul] at h'
  apply pos_of_mul_pos_right _ ht.le
  nlinarith [chord_nonneg (t • u) (x l)]

lemma noFour.strict (h4 : noFour x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z : X} (hz : sphere z) (hj : dot z (x i) = dot z (x j))
    (hk : dot z (x i) = dot z (x k)) (hi : ∀ l, dot z (x l) ≤ dot z (x i))
    (l : Fin n) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) :
    dot z (x l) < dot z (x i) := by
  classical
  by_contra! hl
  have hs : ({l, i, j, k} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun a => ∀ b, dot z (x b) ≤ dot z (x a)) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => (hi b).trans ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hl
    · exact le_rfl
    · exact hj.le
    · exact hk.le
  have h := (Finset.card_le_card hs).trans (h4 z hz)
  simp [hli, hlj, hlk, hij, hik, hjk] at h

lemma face.swap (hf : face x i j k) : face x i k j := by
  obtain ⟨ij, ik, jk, z, hz, hj, hk, hi⟩ := hf
  exact ⟨ik, ij, jk.symm, z, hz, hk, hj, hi⟩

lemma face.cycle (hf : face x i j k) : face x j k i := by
  obtain ⟨ij, ik, jk, z, hz, hj, hk, hi⟩ := hf
  exact ⟨jk, ij.symm, ik.symm, z, hz, hj.symm.trans hk, hj.symm, fun l => (hi l).trans_eq hj⟩

lemma normal_parallel {a b c z : X} (hz : sphere z)
    (hb : dot z a = dot z b) (hc : dot z a = dot z c) :
    (a - c) ⨯₃ (b - c) = (z ⬝ᵥ ((a - c) ⨯₃ (b - c))) • z := by
  change z ⬝ᵥ z = 1 at hz
  change z ⬝ᵥ a = z ⬝ᵥ b at hb
  change z ⬝ᵥ a = z ⬝ᵥ c at hc
  have h : z ⨯₃ ((a - c) ⨯₃ (b - c)) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_comm (a-c), dotProduct_sub,
      hb, ← hc, ← hb, sub_self, zero_smul, zero_smul, sub_self]
  have h' := congrArg (fun w => w ⨯₃ z) h
  rw [cross_cross_eq_smul_sub_smul, hz, one_smul, dotProduct_comm _ z, show (0 : X) ⨯₃ z = 0 by simp] at h'
  exact sub_eq_zero.mp h'

lemma triangle_radius_identity {a b c z : X} (ha : sphere a) (hb : sphere b) (hc : sphere c)
    (hz : sphere z) (h1 : dot z a = dot z b) (h2 : dot z a = dot z c) :
    (1 - dot z c ^ 2) * (((a-c) ⨯₃ (b-c)) ⬝ᵥ ((a-c) ⨯₃ (b-c))) =
      2 * (1 - dot a b) * (1 - dot b c) * (1 - dot a c) := by
  let p := c - dot z c • z
  let T := (a-c) ⨯₃ (b-c)
  have hn := normal_parallel hz h1 h2
  change T = (z ⬝ᵥ T) • z at hn
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  change c ⬝ᵥ c = 1 at hc
  change z ⬝ᵥ z = 1 at hz
  change z ⬝ᵥ a = z ⬝ᵥ b at h1
  change z ⬝ᵥ a = z ⬝ᵥ c at h2
  have hpz : p ⬝ᵥ z = 0 := by
    unfold p
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hz, mul_one, dotProduct_comm c z]
    exact sub_self _
  have hpT : p ⬝ᵥ T = 0 := by
    rw [hn, dotProduct_smul, hpz, smul_zero]
  have hpp : p ⬝ᵥ p = 1 - dot z c ^ 2 := by
    conv_lhs => rhs; unfold p
    rw [dotProduct_sub, dotProduct_smul, hpz, smul_zero, sub_zero]
    unfold p
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hc, sq]
    rfl
  have hpv : p ⬝ᵥ (a-c) = a ⬝ᵥ c - 1 := by
    unfold p
    rw [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub, h2,
      sub_self, smul_zero, sub_zero, dotProduct_comm c a, hc]
  have hpw : (b-c) ⬝ᵥ p = b ⬝ᵥ c - 1 := by
    unfold p
    rw [dotProduct_comm (b-c), sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
      ← h1, h2, sub_self, smul_zero, sub_zero, dotProduct_comm c b, hc]
  have h := cross_dot_cross p T p T
  rw [hpp, hpT, zero_mul, sub_zero] at h
  have he : p ⨯₃ T = (b ⬝ᵥ c - 1) • (a-c) - (a ⬝ᵥ c - 1) • (b-c) := by
    unfold T
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm p (b-c), dotProduct_comm (a-c) p,
      hpv, hpw]
  rw [he] at h
  change (1 - dot z c ^ 2) * (T ⬝ᵥ T) = _
  rw [← h]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ha, hb, hc, dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm c b]
  change _ = 2 * (1 - a ⬝ᵥ b) * (1 - b ⬝ᵥ c) * (1 - a ⬝ᵥ c)
  ring

lemma face.positive_area (hf : face x i j k) (hx : good n x) :
    0 < ((x i - x k) ⨯₃ (x j - x k)) ⬝ᵥ ((x i - x k) ⨯₃ (x j - x k)) := by
  obtain ⟨ij, ik, jk, z, hz, hj, hk, _⟩ := hf
  have ht := triangle_radius_identity (hx.1 i) (hx.1 j) (hx.1 k) hz hj hk
  have hp : 0 < 2 * (1 - dot (x i) (x j)) * (1 - dot (x j) (x k)) *
      (1 - dot (x i) (x k)) := by
    have h1 := sub_pos.mpr (dot_lt_one (hx.1 i) (hx.1 j) (hx.2.ne ij))
    have h2 := sub_pos.mpr (dot_lt_one (hx.1 j) (hx.1 k) (hx.2.ne jk))
    have h3 := sub_pos.mpr (dot_lt_one (hx.1 i) (hx.1 k) (hx.2.ne ik))
    positivity
  apply dot_pos
  intro he
  rw [he, zero_dotProduct, mul_zero] at ht
  exact hp.ne ht

lemma face.det_ne (hf : face x i j k) (hx : net q Q n x) (hQ : Q < H n) :
    (x i ⨯₃ x j) ⬝ᵥ x k ≠ 0 := by
  have hp := hf.positive_area hx.1
  obtain ⟨ij, ik, jk, z, hz, hj, hk, hi⟩ := hf
  have hc : 0 < z ⬝ᵥ x k := by
    change 0 < dot z (x k)
    rw [← hk]
    linarith [hx.support_pos hQ hz hi]
  have hn := normal_parallel hz hj hk
  let T := (x i - x k) ⨯₃ (x j - x k)
  change T = (z ⬝ᵥ T) • z at hn
  change 0 < T ⬝ᵥ T at hp
  have ht : z ⬝ᵥ T ≠ 0 := by
    intro h
    rw [h, zero_smul] at hn
    rw [hn, zero_dotProduct] at hp
    exact lt_irrefl _ hp
  have he : T ⬝ᵥ x k ≠ 0 := by
    rw [hn, smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero ht hc.ne'
  unfold T at he
  rw [dotProduct_comm] at he
  simp only [map_sub, LinearMap.sub_apply, cross_self, sub_zero, dotProduct_sub,
    dot_cross_self, dot_self_cross] at he
  rwa [dotProduct_comm]

open Filter Topology

lemma face.edge (hf : face x i j k) (hx : net q Q n x) (hQ : Q < H n)
    (h4 : noFour x) : edge x i j := by
  have hd := hf.det_ne hx hQ
  obtain ⟨ij, ik, jk, z, hz, hj, hk, hi⟩ := hf
  have hpos := hx.support_pos hQ hz hi
  let w := x i ⨯₃ x j
  let u := (w ⬝ᵥ x k) • w
  have hui : u ⬝ᵥ x i = 0 := by
    unfold u
    rw [smul_dotProduct, dotProduct_comm w (x i)]
    simp [w]
  have huj : u ⬝ᵥ x j = 0 := by
    unfold u
    rw [smul_dotProduct, dotProduct_comm w (x j)]
    simp [w]
  have huk : 0 < u ⬝ᵥ x k := by
    unfold u
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_self_pos.mpr hd
  have hav : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, l ≠ i → l ≠ j →
      dot z (x l) - t * (u ⬝ᵥ x l) < dot z (x i) := by
    apply eventually_all.mpr
    intro l
    by_cases h : l ≠ i ∧ l ≠ j
    · by_cases hl : l = k
      · subst l
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun _ _ => (sub_lt_self _ (mul_pos ht huk)).trans_eq hk.symm
      have hlt := h4.strict ij ik jk hz hj hk hi l h.1 h.2 hl
      have hcont : Continuous (fun t : ℝ => dot z (x l) - t * (u ⬝ᵥ x l)) := by fun_prop
      have hp := hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
      have hev := hp.eventually (gt_mem_nhds (show
          dot z (x l) - 0 * (u ⬝ᵥ x l) < dot z (x i) by simpa using hlt))
      exact hev.mono fun _ hlt' _ _ => hlt'
    exact Eventually.of_forall fun _ li lj => False.elim (h ⟨li, lj⟩)
  obtain ⟨t, ht⟩ := hav.exists
  let v := z - t • u
  have hv (l : Fin n) : v ⬝ᵥ x l = dot z (x l) - t * (u ⬝ᵥ x l) := by
    unfold v
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rfl
  have hvi : v ⬝ᵥ x i = dot z (x i) := by rw [hv, hui, mul_zero, sub_zero]
  have hvj : v ⬝ᵥ x j = dot z (x i) := by rw [hv, huj, mul_zero, sub_zero, hj]
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, zero_dotProduct] at hvi
    linarith
  obtain ⟨s, hs, hsv⟩ := unit_scale hv0
  refine ⟨ij, s • v, hsv, ?_, ?_⟩
  · change (s • v) ⬝ᵥ x i = (s • v) ⬝ᵥ x j
    rw [smul_dotProduct, smul_dotProduct, hvi, hvj]
  intro l li lj
  change (s • v) ⬝ᵥ x l < (s • v) ⬝ᵥ x i
  rw [smul_dotProduct, smul_dotProduct, hvi, hv, smul_eq_mul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (ht l li lj) hs

lemma edge.normal_ne (he : edge x i j) (hx : net q Q n x) (hQ : Q < H n) :
    x i ⨯₃ x j ≠ 0 := by
  obtain ⟨ij, z, hz, hj, hs⟩ := he
  have hi : ∀ l, dot z (x l) ≤ dot z (x i) := by
    intro l
    by_cases li : l = i
    · exact le_of_eq (by rw [li])
    by_cases lj : l = j
    · exact le_of_eq (by rw [lj, hj])
    exact (hs l li lj).le
  have hpos : 0 < z ⬝ᵥ x i := lt_trans (by norm_num : (0:ℝ) < 1/2) (hx.support_pos hQ hz hi)
  intro h
  change z ⬝ᵥ x i = z ⬝ᵥ x j at hj
  have ht := cross_cross_eq_smul_sub_smul' z (x i) (x j)
  rw [h, map_zero, dotProduct_comm (x i), ← hj, ← smul_sub] at ht
  exact smul_ne_zero hpos.ne' (sub_ne_zero.mpr (hx.1.2.ne ij)) ht.symm

lemma edge.face_toward (he : edge x i j) (hx : net q Q n x) (hQ : Q < H n)
    {u : X} (hu : u ≠ 0) (hui : u ⬝ᵥ x i = 0) (huj : u ⬝ᵥ x j = 0) :
    ∃ k, face x i j k ∧ 0 < u ⬝ᵥ x k := by
  classical
  obtain ⟨ij, z, hz, hj, hs⟩ := he
  have hi : ∀ l, dot z (x l) ≤ dot z (x i) := by
    intro l
    by_cases li : l = i
    · exact le_of_eq (by rw [li])
    by_cases lj : l = j
    · exact le_of_eq (by rw [lj, hj])
    exact (hs l li lj).le
  let S := Finset.univ.filter fun l => 0 < u ⬝ᵥ x l
  let r := fun l => (dot z (x i) - dot z (x l)) / (u ⬝ᵥ x l)
  have hS : S.Nonempty := by
    obtain ⟨l, hl⟩ := hx.positive hQ hu
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  obtain ⟨k, hk, hr⟩ := S.exists_min_image r hS
  have hpk := (Finset.mem_filter.mp hk).2
  have ik : i ≠ k := by intro h; rw [← h, hui] at hpk; exact lt_irrefl _ hpk
  have jk : j ≠ k := by intro h; rw [← h, huj] at hpk; exact lt_irrefl _ hpk
  have ht : 0 < r k := div_pos (sub_pos.mpr (hs _ ik.symm jk.symm)) hpk
  let v := z + r k • u
  have hv (l : Fin n) : v ⬝ᵥ x l = dot z (x l) + r k * (u ⬝ᵥ x l) := by
    unfold v
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rfl
  have hvi : v ⬝ᵥ x i = dot z (x i) := by rw [hv, hui, mul_zero, add_zero]
  have hvj : v ⬝ᵥ x j = dot z (x i) := by rw [hv, huj, mul_zero, add_zero, hj]
  have hvk : v ⬝ᵥ x k = dot z (x i) := by rw [hv]; unfold r; rw [div_mul_cancel₀ _ hpk.ne']; ring
  have hvs (l : Fin n) : v ⬝ᵥ x l ≤ dot z (x i) := by
    rw [hv]
    by_cases hl : 0 < u ⬝ᵥ x l
    · have h := hr l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      linarith [(le_div_iff₀ hl).mp h]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hl))).trans (hi l)
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at hvi
    linarith [hx.support_pos hQ hz hi]
  obtain ⟨s, hsp, hsv⟩ := unit_scale hv0
  refine ⟨k, ⟨ij, ik, jk, s • v, hsv, ?_, ?_, ?_⟩, hpk⟩
  · change (s • v) ⬝ᵥ x i = (s • v) ⬝ᵥ x j
    rw [smul_dotProduct, smul_dotProduct, hvi, hvj]
  · change (s • v) ⬝ᵥ x i = (s • v) ⬝ᵥ x k
    rw [smul_dotProduct, smul_dotProduct, hvi, hvk]
  intro l
  change (s • v) ⬝ᵥ x l ≤ (s • v) ⬝ᵥ x i
  rw [smul_dotProduct, smul_dotProduct, hvi, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hvs l) hsp.le

lemma edge.opposite (he : edge x i j) (hx : net q Q n x) (hQ : Q < H n) :
    (∃ k, face x i j k ∧ 0 < (x i ⨯₃ x j) ⬝ᵥ x k) ∧
    (∃ l, face x i j l ∧ (x i ⨯₃ x j) ⬝ᵥ x l < 0) := by
  have hu := he.normal_ne hx hQ
  have hui : (x i ⨯₃ x j) ⬝ᵥ x i = 0 := by rw [dotProduct_comm, dot_self_cross]
  have huj : (x i ⨯₃ x j) ⬝ᵥ x j = 0 := by rw [dotProduct_comm, dot_cross_self]
  refine ⟨he.face_toward hx hQ hu hui huj, ?_⟩
  obtain ⟨l, hl, hs⟩ := he.face_toward hx hQ (neg_ne_zero.mpr hu)
    (by rw [neg_dotProduct, hui, neg_zero]) (by rw [neg_dotProduct, huj, neg_zero])
  rw [neg_dotProduct, neg_pos] at hs
  exact ⟨l, hl, hs⟩

lemma edge.other_face (he : edge x i j) (hx : net q Q n x) (hQ : Q < H n)
    (_h4 : noFour x) (k : Fin n) : ∃ l, face x i j l ∧ l ≠ k := by
  obtain ⟨⟨l, hl, hp⟩, ⟨m, hm, hn⟩⟩ := he.opposite hx hQ
  by_cases h : l = k
  · subst k
    exact ⟨m, hm, fun e => by rw [e] at hn; exact hp.asymm hn⟩
  exact ⟨l, hl, h⟩

lemma face.opposite_sign {l : Fin n} (hf : face x i j k) (hg : face x i j l)
    (hkl : k ≠ l) (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) :
    ((x i ⨯₃ x j) ⬝ᵥ x k) * ((x i ⨯₃ x j) ⬝ᵥ x l) < 0 := by
  let u := x i ⨯₃ x j
  have hu : u ≠ 0 := (hf.edge hx hQ h4).normal_ne hx hQ
  obtain ⟨ij, ik, jk, z, hz, zj, zk, zi⟩ := hf
  obtain ⟨_, il, jl, w, hw, wj, wl, wi⟩ := hg
  have zl := h4.strict ij ik jk hz zj zk zi l il.symm jl.symm hkl.symm
  have wk := h4.strict ij il jl hw wj wl wi k ik.symm jk.symm hkl
  have zp : 0 < dot z (x i) := by linarith [hx.support_pos hQ hz zi]
  have wp : 0 < dot w (x i) := by linarith [hx.support_pos hQ hw wi]
  let v := (dot w (x i)) • z - (dot z (x i)) • w
  have hv (a : Fin n) : v ⬝ᵥ x a =
      dot w (x i) * dot z (x a) - dot z (x i) * dot w (x a) := by
    unfold v
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rfl
  have vi : v ⬝ᵥ x i = 0 := by rw [hv]; ring
  have vj : x j ⬝ᵥ v = 0 := by rw [dotProduct_comm, hv, ← zj, ← wj]; ring
  have vk : 0 < v ⬝ᵥ x k := by
    rw [hv, ← zk]
    linarith [mul_lt_mul_of_pos_left wk zp]
  have vl : v ⬝ᵥ x l < 0 := by
    rw [hv, ← wl]
    linarith [mul_lt_mul_of_pos_left zl wp]
  have hpar : v ⨯₃ u = 0 := by
    unfold u
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm v (x j), vj, dotProduct_comm (x i) v,
      vi, zero_smul, zero_smul, sub_self]
  have hvec := cross_cross_eq_smul_sub_smul v u u
  rw [hpar, show (0 : X) ⨯₃ u = 0 by simp, eq_comm, sub_eq_zero] at hvec
  have hs (a : Fin n) : (v ⬝ᵥ u) * (u ⬝ᵥ x a) = (u ⬝ᵥ u) * (v ⬝ᵥ x a) := by
    have hs' : ((v ⬝ᵥ u) • u) ⬝ᵥ x a = ((u ⬝ᵥ u) • v) ⬝ᵥ x a := by rw [hvec]
    rwa [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hs'
  have ht : (v ⬝ᵥ u)^2 * ((u ⬝ᵥ x k) * (u ⬝ᵥ x l)) < 0 := by
    rw [sq, mul_mul_mul_comm, hs k, hs l]
    exact mul_neg_of_pos_of_neg (mul_pos (dot_pos hu) vk) (mul_neg_of_pos_of_neg (dot_pos hu) vl)
  exact neg_of_mul_neg_right ht (sq_nonneg _)

lemma edge.exactly_two (he : edge x i j) (hx : net q Q n x) (hQ : Q < H n)
    (h4 : noFour x) :
    ∃ k l, k ≠ l ∧ 0 < (x i ⨯₃ x j) ⬝ᵥ x k ∧ (x i ⨯₃ x j) ⬝ᵥ x l < 0 ∧
      ∀ m, face x i j m ↔ m = k ∨ m = l := by
  obtain ⟨⟨k, fk, hp⟩, ⟨l, fl, hn⟩⟩ := he.opposite hx hQ
  refine ⟨k, l, fun e => by rw [e] at hp; exact hp.asymm hn, hp, hn, fun m => ⟨?_, ?_⟩⟩
  · intro fm
    by_cases hm : m = k
    · exact Or.inl hm
    right
    by_contra ml
    have hs := fm.opposite_sign fk hm hx hQ h4
    have ht := fm.opposite_sign fl ml hx hQ h4
    exact (mul_pos_of_neg_of_neg (neg_of_mul_neg_left hs hp.le) hn).not_ge ht.le
  rintro (rfl | rfl)
  · exact fk
  · exact fl

lemma face.area_bound (hf : face x i j k) (hx : net q Q n x) (hq : 0 < q) :
    q^6 ≤ 4 * Q^2 * H n^4 * (((x i - x k) ⨯₃ (x j - x k)) ⬝ᵥ
      ((x i - x k) ⨯₃ (x j - x k))) := by
  have hA := hf.positive_area hx.1
  obtain ⟨ij, ik, jk, z, hz, hj, hk, hi⟩ := hf
  let T := (x i - x k) ⨯₃ (x j - x k)
  have hR : H n ^ 2 * (1 - dot z (x k) ^ 2) ≤ Q^2 := by
    have hs := hx.support (i := k) hz (fun l => (hi l).trans_eq hk)
    have hr : 1 - dot z (x k) ^ 2 ≤ chord z (x k) ^ 2 := by
      rw [chord_sq_sphere hz (hx.1.1 k)]
      nlinarith [sq_nonneg (1 - dot z (x k))]
    refine le_trans (mul_le_mul_of_nonneg_left hr (sq_nonneg (H n))) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (H_nonneg n) (chord_nonneg _ _)) hs _
  have hid := triangle_radius_identity (hx.1.1 i) (hx.1.1 j) (hx.1.1 k) hz hj hk
  change (1 - dot z (x k) ^ 2) * (T ⬝ᵥ T) = _ at hid
  have Hq := mul_le_mul_of_nonneg_right hR
    (show 0 ≤ 4 * H n ^ 4 * (T ⬝ᵥ T) from
      mul_nonneg (by positivity) hA.le)
  have h1 := hx.2.1 i j ij
  have h2 := hx.2.1 j k jk
  have h3 := hx.2.1 i k ik
  change q^6 ≤ 4 * Q^2 * H n^4 * (T ⬝ᵥ T)
  calc
    q^6 = q^2 * q^2 * q^2 := by ring
    _ ≤ (H n * chord (x i) (x j))^2 * (H n * chord (x j) (x k))^2 *
        (H n * chord (x i) (x k))^2 := by gcongr
    _ = 4 * H n ^ 6 * ((1 - dot z (x k)^2) * (T ⬝ᵥ T)) := by
      rw [mul_pow (H n), mul_pow (H n), mul_pow (H n), chord_sq_sphere (hx.1.1 i) (hx.1.1 j),
        chord_sq_sphere (hx.1.1 j) (hx.1.1 k), chord_sq_sphere (hx.1.1 i) (hx.1.1 k), hid]
      ring
    _ ≤ _ := by linarith only [Hq]

lemma face.radius_bound (hf : face x i j k) (hx : net q Q n x) :
    ∃ z : X, ∃ r : ℝ, sphere z ∧ dot z (x i) = r ∧ dot z (x j) = r ∧ dot z (x k) = r ∧
      (∀ l, dot z (x l) ≤ r) ∧ 0 ≤ 1 - r^2 ∧ H n ^ 2 * (1 - r^2) ≤ Q^2 ∧
      (∀ l, dot z (x l) = r → chord (r • z) (x l) ^ 2 = 1 - r^2) := by
  obtain ⟨_, _, _, z, hz, hj, hk, hi⟩ := hf
  let r := dot z (x i)
  have hd (l : Fin n) (hl : dot z (x l) = r) : chord (r • z) (x l) ^ 2 = 1 - r^2 := by
    have hs : x l ⬝ᵥ x l = 1 := hx.1.1 l
    have ht : z ⬝ᵥ z = 1 := hz
    change z ⬝ᵥ x l = r at hl
    rw [chord_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs,
      dotProduct_comm (x l) (r • z), smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ht, hl]
    ring
  refine ⟨z, r, hz, rfl, hj.symm, hk.symm, hi, ?_, ?_, hd⟩
  · rw [← hd i rfl]
    exact sq_nonneg _
  have hr : 1 - r^2 ≤ chord z (x i) ^ 2 := by
    rw [chord_sq_sphere hz (hx.1.1 i)]
    unfold r
    nlinarith [sq_nonneg (1 - dot z (x i))]
  refine le_trans (mul_le_mul_of_nonneg_left hr (sq_nonneg (H n))) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (H_nonneg n) (chord_nonneg _ _)) (hx.support hz hi) _

lemma coordinate_le (a b : X) (l : Fin 3) : |a l - b l| ≤ chord a b := by
  have hs : (a l - b l)^2 ≤ ∑ t, (a t - b t)^2 :=
    Finset.single_le_sum (f := fun t => (a t - b t)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hs)

def packingBound (q C : ℝ) : ℕ :=
  Fintype.card (Fin 3 → ↥(Finset.Icc ⌊-(2*C/q)⌋ ⌊2*C/q⌋))

lemma net.packing (hx : net q Q n x) (hq : 0 < q) {C : ℝ} {z : X}
    (s : Finset (Fin n)) (hs : ∀ a ∈ s, H n * chord z (x a) ≤ C) :
    s.card ≤ packingBound q C := by
  let p (a : ↥s) (l : Fin 3) := 2 * (H n * (z l - x a l)) / q
  have hbounded (a : ↥s) (l : Fin 3) : |p a l| ≤ 2*C/q := by
    unfold p
    rw [abs_div, abs_of_pos hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_of_nonneg (H_nonneg n)]
    apply div_le_div_of_nonneg_right _ hq.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (coordinate_le z (x a) l) (H_nonneg n)).trans (hs a a.2)
  let g : ↥s → (Fin 3 → ↥(Finset.Icc ⌊-(2*C/q)⌋ ⌊2*C/q⌋)) :=
    fun a l => ⟨⌊p a l⌋, Finset.mem_Icc.mpr
      ⟨Int.floor_mono (abs_le.mp (hbounded a l)).1, Int.floor_mono (abs_le.mp (hbounded a l)).2⟩⟩
  have hinj : Function.Injective g := by
    intro a b he
    by_contra hne
    have hsep := hx.2.1 a b (fun h => hne (Subtype.ext h))
    have hclose (l : Fin 3) : (H n * (x a l - x b l))^2 ≤ (q/2)^2 := by
      have hfl : ⌊p a l⌋ = ⌊p b l⌋ := congrArg Subtype.val (congrFun he l)
      have hfa := Int.lt_floor_add_one (p a l)
      have hfb := Int.lt_floor_add_one (p b l)
      rw [hfl] at hfa
      rw [← hfl] at hfb
      have hu : p a l - p b l < 1 := by linarith only [hfa, Int.floor_le (p b l)]
      have hv : p b l - p a l < 1 := by linarith only [hfb, Int.floor_le (p a l)]
      unfold p at hu hv
      rw [← sub_div, div_lt_iff₀ hq] at hu hv
      have hl : -(q/2) ≤ H n * (x a l - x b l) := by linarith only [hu]
      have hr : H n * (x a l - x b l) ≤ q/2 := by linarith only [hv]
      exact sq_le_sq.mpr ((abs_le.mpr ⟨hl,hr⟩).trans (le_abs_self _))
    have hlt : (H n * chord (x a) (x b))^2 < q^2 := by
      rw [mul_pow, chord_sq, dotProduct, Fin.sum_univ_three]
      simp only [Pi.sub_apply]
      linarith only [hclose 0, hclose 1, hclose 2, sq_pos_of_pos hq]
    exact hlt.not_ge (pow_le_pow_left₀ hq.le hsep 2)
  simpa only [packingBound, Fintype.card_coe] using Fintype.card_le_of_injective g hinj

lemma net.degree_bound (hx : net q Q n x) (hq : 0 < q) (a : Fin n)
    [DecidablePred (edge x a)] :
    (Finset.univ.filter (edge x a)).card ≤ packingBound q (2*Q) := by
  apply hx.packing hq (z := x a)
  intro b hb
  exact ((Finset.mem_filter.mp hb).2.bounds hx).2

private lemma rotate_sum (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

open scoped Classical in
lemma net.face_sum (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, if face x i j k then f i j + f j k + f k i else 0) =
      6 * ∑ i, ∑ j, if edge x i j then f i j else 0 := by
  let F := fun i j k => if face x i j k then f i j else 0
  have hcount (i j : Fin n) : (∑ k, F i j k) = 2 * (if edge x i j then f i j else 0) := by
    by_cases he : edge x i j
    · obtain ⟨a, b, hab, _, _, hf⟩ := he.exactly_two hx hQ h4
      have heq : Finset.univ.filter (face x i j) = {a, b} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, Finset.mem_insert,
          Finset.mem_singleton]
      unfold F
      rw [← Finset.sum_filter, heq, Finset.sum_insert (by simpa using hab),
        Finset.sum_singleton, ite_eq_left he, two_mul]
    have hnf : ∀ k, ¬ face x i j k := fun _ hf => he (hf.edge hx hQ h4)
    simp [F, hnf, he]
  have hsum : (∑ i, ∑ j, ∑ k, F i j k) =
      2 * ∑ i, ∑ j, if edge x i j then f i j else 0 := by
    simp only [hcount, Finset.mul_sum]
  have hrot : (∑ i, ∑ j, ∑ k, F k i j) = ∑ i, ∑ j, ∑ k, F j k i :=
    rotate_sum (fun i j k => F j k i)
  calc
    _ = ∑ i, ∑ j, ∑ k, (F i j k + F j k i + F k i j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hf : face x i j k
      · simp only [F, ite_eq_left hf, ite_eq_left hf.cycle, ite_eq_left hf.cycle.cycle]
      have h1 : ¬ face x j k i := fun h => hf h.cycle.cycle
      have h2 : ¬ face x k i j := fun h => hf h.cycle
      simp [F, hf, h1, h2]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hrot, rotate_sum F, hsum]
      ring

def affineBound (q Q : ℝ) := 64 * Q^4 / q^6

def affineErrorBound (q Q : ℝ) := (2*Q+1)^2 * affineBound q Q ^ 2

def faceStrain {n : ℕ} (x : Fin n → X) (i j k : Fin n) :=
  (H n * chord (x i) (x j) - 1)^2 + (H n * chord (x j) (x k) - 1)^2 +
    (H n * chord (x k) (x i) - 1)^2

lemma affineBound_pos (hq : 0 < q) (hQ : 0 < Q) : 0 < affineBound q Q := by
  unfold affineBound
  positivity

lemma affineErrorBound_pos (hq : 0 < q) (hQ : 0 < Q) : 0 < affineErrorBound q Q := by
  unfold affineErrorBound affineBound
  positivity

lemma faceStrain_nonneg (x : Fin n → X) (i j k : Fin n) : 0 ≤ faceStrain x i j k := by
  unfold faceStrain
  positivity

private lemma gram_control (a b r s t e : ℝ) (hq : 0 < q)
    (hr : r ≤ 4*Q^2) (hs : s ≤ 4*Q^2) (hdet : q^6 ≤ 4*Q^2 * (r*s - t^2))
    (he : e = a^2*r + 2*a*b*t + b^2*s) (he0 : 0 ≤ e) :
    a^2 + a*b + b^2 ≤ affineBound q Q * e := by
  have h1 : a^2 + a*b + b^2 ≤ 2 * (a^2+b^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]
  have h2 : (a^2+b^2) * (r*s - t^2) ≤ (r+s) * e := by
    rw [he]
    linarith only [sq_nonneg (r*a+t*b), sq_nonneg (t*a+s*b)]
  have h3 : (r+s) * e ≤ (8*Q^2) * e :=
    mul_le_mul_of_nonneg_right (by linarith only [hr, hs]) he0
  unfold affineBound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2 * (a^2 + b^2)) * (4 * Q^2 * (r*s - t^2)) :=
      mul_le_mul h1 hdet (by positivity) (by positivity)
    _ = 8 * Q^2 * ((a^2+b^2) * (r*s - t^2)) := by ring
    _ ≤ 8 * Q^2 * ((8*Q^2) * e) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = _ := by ring

private lemma squared_edge_error {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 2*Q) :
    (r^2-1)^2 ≤ (2*Q+1)^2 * (r-1)^2 := by
  rw [show r^2-1 = (r+1)*(r-1) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [hu] : r+1 ≤ 2*Q+1) 2) (sq_nonneg _)

private lemma three_terms (a b r s t : ℝ) :
    (a*(a+b)*r + b*(a+b)*s - a*b*t)^2 ≤
    (a^2 + a*b + b^2)^2 * (t^2 + s^2 + r^2) := by
  linarith only [sq_nonneg (a*(a+b)*s - b*(a+b)*r),
    sq_nonneg (a*(a+b)*t + a*b*r), sq_nonneg (b*(a+b)*t + a*b*s)]

private lemma gram_error (a b r s t e : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : r ≤ 2*Q) (hv : s ≤ 2*Q) (hw : t ≤ 2*Q)
    (he : e = a^2*r^2 + a*b*(r^2 + s^2 - t^2) + b^2*s^2)
    (hc : a^2 + a*b + b^2 ≤ affineBound q Q * e) :
    |(a^2+a*b+b^2)-e|^2 ≤
    affineErrorBound q Q * ((t-1)^2 + (s-1)^2 + (r-1)^2) * e^2 := by
  have h1 : a^2 + a*b + b^2 - e =
      -(a*(a+b)*(r^2-1) + b*(a+b)*(s^2-1) - a*b*(t^2-1)) := by rw [he]; ring
  have h2 : (t^2-1)^2 + (s^2-1)^2 + (r^2-1)^2 ≤
      (2*Q+1)^2 * ((t-1)^2 + (s-1)^2 + (r-1)^2) := by
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add (squared_edge_error ht hw) (squared_edge_error hs hv))
      (squared_edge_error hr hu)
  have h3 : 0 ≤ a^2 + a*b + b^2 := by
    linarith only [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  rw [sq_abs, h1, neg_sq]
  apply (three_terms a b (r^2-1) (s^2-1) (t^2-1)).trans
  refine (mul_le_mul (pow_le_pow_left₀ h3 hc 2) h2 (by positivity) (sq_nonneg _)).trans_eq ?_
  unfold affineErrorBound
  ring

private lemma gram_expand (u v : X) (a b h : ℝ) :
    h^2 * ((a • u + b • v) ⬝ᵥ (a • u + b • v)) =
    a^2 * (h^2 * (u ⬝ᵥ u)) + 2*a*b * (h^2 * (u ⬝ᵥ v)) + b^2 * (h^2 * (v ⬝ᵥ v)) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v u]
  ring

lemma face.affine_metric (hf : face x i j k) (hx : net q Q n x) (hq : 0 < q)
    (hQ : Q < H n) (h4 : noFour x) (a b : ℝ) :
    let v := a • (x i - x k) + b • (x j - x k)
    let E := H n ^ 2 * (v ⬝ᵥ v)
    a^2 + a*b + b^2 ≤ affineBound q Q * E ∧
      |(a^2 + a*b + b^2) - E|^2 ≤ affineErrorBound q Q * faceStrain x i j k * E^2 := by
  let u := x i - x k
  let w := x j - x k
  let r := H n * chord (x k) (x i)
  let s := H n * chord (x j) (x k)
  let t := H n * chord (x i) (x j)
  let m := H n^2 * (u ⬝ᵥ w)
  let v := a • u + b • w
  let E := H n^2 * (v ⬝ᵥ v)
  have br : q ≤ r ∧ r ≤ 2*Q := (hf.cycle.cycle.edge hx hQ h4).bounds hx
  have bs : q ≤ s ∧ s ≤ 2*Q := (hf.cycle.edge hx hQ h4).bounds hx
  have bt : q ≤ t ∧ t ≤ 2*Q := (hf.edge hx hQ h4).bounds hx
  have hr : r^2 = H n^2 * (u ⬝ᵥ u) := by
    unfold r u
    rw [mul_pow, chord_sq, ← neg_sub (x i) (x k), neg_dotProduct, dotProduct_neg, neg_neg]
  have hs : s^2 = H n^2 * (w ⬝ᵥ w) := by
    unfold s w
    rw [mul_pow, chord_sq]
  have ht : t^2 = r^2 + s^2 - 2*m := by
    unfold t m
    rw [mul_pow, chord_sq, hr, hs, show x i - x j = u - w by unfold u w; abel,
      sub_dotProduct u w (u-w), dotProduct_sub u u w, dotProduct_sub w u w, dotProduct_comm w u]
    ring
  have he : E = a^2*r^2 + 2*a*b*m + b^2*s^2 := by
    rw [hr, hs]
    exact gram_expand u w a b (H n)
  have he0 : 0 ≤ E := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _ => mul_self_nonneg (v l))
  have hdet : q^6 ≤ 4*Q^2 * (r^2 * s^2 - m^2) := by
    have h := hf.area_bound hx hq
    change q^6 ≤ 4 * Q^2 * H n^4 * ((u ⨯₃ w) ⬝ᵥ (u ⨯₃ w)) at h
    rw [cross_dot_cross, dotProduct_comm w u] at h
    rw [hr, hs]
    unfold m
    exact h.trans_eq (by ring)
  have hr' : r^2 ≤ 4*Q^2 :=
    (pow_le_pow_left₀ (hq.le.trans br.1) br.2 2).trans_eq (by ring)
  have hs' : s^2 ≤ 4*Q^2 :=
    (pow_le_pow_left₀ (hq.le.trans bs.1) bs.2 2).trans_eq (by ring)
  have hctrl := gram_control a b (r^2) (s^2) m E hq hr' hs' hdet he he0
  refine ⟨hctrl, ?_⟩
  exact gram_error a b r s t E (hq.le.trans br.1) (hq.le.trans bs.1) (hq.le.trans bt.1)
    br.2 bs.2 bt.2 (by rw [he, ht]; ring) hctrl

namespace Grid

open Real Metric

def hat (u : ℝ) := smoothTransition (u+1) - smoothTransition u

lemma hat_nonneg (u : ℝ) : 0 ≤ hat u :=
  sub_nonneg.mpr (smoothTransition.monotone (by linarith : u ≤ u+1))

lemma hat_le (u : ℝ) : hat u ≤ 1 :=
  (sub_le_self _ (smoothTransition.nonneg u)).trans (smoothTransition.le_one _)

lemma hat_range {u : ℝ} (hu : hat u ≠ 0) : |u| < 1 := by
  rw [abs_lt]
  constructor
  · by_contra! h
    apply hu
    unfold hat
    rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos
      (by linarith), sub_zero]
  · by_contra! h
    apply hu
    unfold hat
    rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le h, sub_self]

lemma hat_smooth : ContDiff ℝ 2 hat := by
  have hs : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  exact (hs.comp (contDiff_id.add contDiff_const)).sub hs

def tile (z : ℂ) : ℂ := ((hat z.re * hat z.im : ℝ) : ℂ)

lemma tile_smooth : ContDiff ℝ 2 tile :=
  Complex.ofRealCLM.contDiff.comp
    ((hat_smooth.comp Complex.reCLM.contDiff).mul (hat_smooth.comp Complex.imCLM.contDiff))

lemma tile_le (z : ℂ) : ‖tile z‖ ≤ 1 := by
  unfold tile
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (hat_nonneg _) (hat_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hat_le _) (hat_nonneg _)).trans (by rw [one_mul]; apply hat_le)

lemma tile_range {z : ℂ} (hz : tile z ≠ 0) : ‖z‖ ≤ 2 := by
  have hr : hat z.re ≠ 0 := fun h => hz (by simp [tile, h])
  have hi : hat z.im ≠ 0 := fun h => hz (by simp [tile, h])
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hat_range hr, hat_range hi])

lemma tile_compact : HasCompactSupport tile := by
  apply (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact tile_range hz

def weight (t : ℝ) (c z : ℂ) := tile ((4/t) • (z-c))

lemma weight_support {t : ℝ} (ht : 0 < t) (c : ℂ) :
    tsupport (weight t c) ⊆ closedBall c (t/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have h := tile_range (z := (4/t) • (z-c)) hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ ht] at h
  rw [mem_closedBall, dist_eq_norm]
  linarith

lemma weight_smooth (t : ℝ) (c : ℂ) : ContDiff ℝ 2 (weight t c) :=
  tile_smooth.comp (show ContDiff ℝ 2 (fun z : ℂ => (4/t) • (z-c)) by fun_prop)

lemma weight_grad {K t : ℝ} (hK : ∀ z, ‖fderiv ℝ tile z‖ ≤ K) (ht : 0 < t)
    (c z : ℂ) : ‖fderiv ℝ (weight t c) z‖ ≤ 4*K/t := by
  let L := (4/t) • ContinuousLinearMap.id ℝ ℂ
  let g := fun w : ℂ => (4/t) • (w-c)
  have hL : HasFDerivAt g L z := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c).const_smul (4/t)
  have hw : HasFDerivAt (weight t c) ((fderiv ℝ tile (g z)).comp L) z :=
    ((tile_smooth.differentiable (by norm_num)) (g z)).hasFDerivAt.comp z hL
  have he : ‖L‖ = 4/t := by
    unfold L
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ContinuousLinearMap.norm_id,
      mul_one]
  rw [hw.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [he]
  exact (mul_le_mul_of_nonneg_right (hK _) (by positivity : (0 : ℝ) ≤ 4/t)).trans_eq (by ring)

lemma sum_hat (N : ℕ) {u : ℝ} (hu : |u| ≤ (N : ℝ)) :
    ∑ i : Fin (2*N+1), hat (u - ((i.val : ℝ) - N)) = 1 := by
  let g := fun i : ℕ => smoothTransition (u - ((i:ℝ) - N) + 1)
  have he (i : ℕ) : hat (u - ((i:ℝ) - N)) = g i - g (i+1) := by
    unfold g hat
    push_cast
    ring_nf
  let m := 2*N+1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => hat (u - ((i:ℝ) - N)))]
  simp_rw [he]
  have h := Finset.sum_range_sub g m
  have h0 : g 0 = 1 := by
    apply smoothTransition.one_of_one_le
    push_cast
    linarith [(abs_le.mp hu).1]
  have hm : g m = 0 := by
    apply smoothTransition.zero_of_nonpos
    unfold m
    push_cast
    linarith [(abs_le.mp hu).2]
  rw [h0, hm, Finset.sum_sub_distrib] at h
  rw [Finset.sum_sub_distrib]
  unfold m at h
  linarith

abbrev Idx (N : ℕ) := Fin (2*N+1) × Fin (2*N+1)

def center (N : ℕ) (t : ℝ) (p : Idx N) : ℂ :=
  ⟨t/4 * ((p.1.val : ℝ) - N), t/4 * ((p.2.val : ℝ) - N)⟩

lemma sum_weight (N : ℕ) {t : ℝ} (ht : 0 < t) (hN : 2/t ≤ (N:ℝ))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) (1/2)) :
    ∑ p : Idx N, weight t (center N t p) z = 1 := by
  rw [mem_ball, dist_zero_right] at hz
  have hcoord (a : ℝ) (ha : |a| ≤ ‖z‖) : |4/t * a| ≤ (N : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (by linarith : 4 * |a| ≤ 2) ht.le).trans hN
  have hre := sum_hat N (hcoord _ (Complex.abs_re_le_norm z))
  have him := sum_hat N (hcoord _ (Complex.abs_im_le_norm z))
  have he (p : Idx N) : weight t (center N t p) z =
      ((hat (4/t*z.re - ((p.1.val:ℝ)-N)) * hat (4/t*z.im - ((p.2.val:ℝ)-N)) : ℝ) : ℂ) := by
    have hid (a b : ℝ) : 4/t * (a - t/4*b) = 4/t*a - b := by field_simp
    simp only [weight, tile, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, center, hid]
  simp only [he, Fintype.sum_prod_type, ← Complex.ofReal_sum, ← Finset.mul_sum,
    him, hre, mul_one, Complex.ofReal_one]

lemma center_norm {N : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t < 1/32)
    (hN : (N:ℝ)*t ≤ 2+t) (p : Idx N) : ‖center N t p‖ + 4*t ≤ 1 := by
  have hc (i : Fin (2*N+1)) : |t/4 * ((i.val:ℝ)-N)| ≤ 17/32 := by
    have h : i.val ≤ 2*N := by omega
    have h' : (i.val:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast h
    rw [abs_mul, abs_of_pos (by positivity : 0 < t/4)]
    have he : |(i.val:ℝ)-N| ≤ (N:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) i.val)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t/4)).trans (by linarith)
  have hsq (i : Fin (2*N+1)) : (t/4 * ((i.val:ℝ)-N))^2 ≤ (17/32:ℝ)^2 :=
    sq_le_sq.mpr ((hc i).trans (le_abs_self _))
  have hb : ‖center N t p‖ ^ 2 ≤ 2 * (17/32:ℝ)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    unfold center
    dsimp only
    linarith [hsq p.1, hsq p.2]
  nlinarith [sq_nonneg (‖center N t p‖ - 7/8)]

lemma idx_unique {N : ℕ} {t : ℝ} (ht : 0 < t) {a b : Fin (2*N+1)}
    (he : a.val % 33 = b.val % 33)
    (h : |t/4 * ((a.val:ℝ)-N) - t/4 * ((b.val:ℝ)-N)| ≤ 8*t) : a = b := by
  have h1 : (a.val:ℝ) ≤ (b.val:ℝ) + 32 := by
    apply le_of_mul_le_mul_left _ ht
    linarith [(abs_le.mp h).2]
  have h2 : (b.val:ℝ) ≤ (a.val:ℝ) + 32 := by
    apply le_of_mul_le_mul_left _ ht
    linarith [(abs_le.mp h).1]
  have ha : a.val ≤ b.val + 32 := by exact_mod_cast h1
  have hb : b.val ≤ a.val + 32 := by exact_mod_cast h2
  apply Fin.ext
  omega

lemma overlap {m N : ℕ} {t : ℝ} (ht : 0 < t) (e : Fin m ≃ Idx N) (z : ℂ) :
    ((Finset.univ.filter (fun i => dist z (center N t (e i)) ≤ 4*t)).card : ℝ) ≤ 1089 := by
  let s := Finset.univ.filter (fun i => dist z (center N t (e i)) ≤ 4*t)
  let g : ↥s → Fin 33 × Fin 33 := fun i =>
    (⟨(e i).1.val % 33, Nat.mod_lt _ (by decide)⟩, ⟨(e i).2.val % 33, Nat.mod_lt _ (by decide)⟩)
  have hinj : Function.Injective g := by
    intro a b he
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    have hdist : ‖center N t (e a) - center N t (e b)‖ ≤ 8*t := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ z _).trans
      rw [dist_comm _ z]
      linarith
    apply Subtype.ext
    apply e.injective
    apply Prod.ext
    · apply idx_unique ht (congrArg (fun p : Fin 33 × Fin 33 => p.1.val) he)
      exact (Complex.abs_re_le_norm _).trans hdist
    · apply idx_unique ht (congrArg (fun p : Fin 33 × Fin 33 => p.2.val) he)
      exact (Complex.abs_im_le_norm _).trans hdist
  have h := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  exact_mod_cast (show s.card ≤ 1089 from h)

end Grid

open Grid Metric in
theorem grid_partition :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t < 1/32 →
      ∃ m : ℕ, ∃ c : Fin m → ℂ, ∃ w : Fin m → ℂ → ℂ,
        (m:ℝ)*t^2 ≤ C ∧ (∀ i, ‖c i‖ + 4*t ≤ 1) ∧
        (∀ z : ℂ, ((Finset.univ.filter (fun i => dist z (c i) ≤ 4*t)).card : ℝ) ≤ C) ∧
        (∀ i, ContDiff ℝ 2 (w i) ∧ HasCompactSupport (w i) ∧
          tsupport (w i) ⊆ ball (c i) t ∧ (∀ z, ‖w i z‖ ≤ 1) ∧
          (∀ z, ‖fderiv ℝ (w i) z‖ ≤ C/t)) ∧ ∀ z ∈ ball (0:ℂ) (1/2), ∑ i, w i z = 1 := by
  obtain ⟨K,hK⟩ := (tile_compact.fderiv ℝ).exists_bound_of_continuous
    (tile_smooth.continuous_fderiv (by norm_num))
  let C := max 1089 (4*K)
  have hC : 1089 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro t ht ht'
  let N := ⌈2/t⌉₊
  let m := Fintype.card (Idx N)
  let e : Fin m ≃ Idx N := (Fintype.equivFin _).symm
  let c := fun i => center N t (e i)
  have hN : (N:ℝ)*t ≤ 2+t := by
    have hh : (N:ℝ) < 2/t + 1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2/t)
    have hh' := mul_lt_mul_of_pos_right hh ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hh'
    exact hh'.le
  refine ⟨m, c, fun i => weight t (c i), ?_, fun i => center_norm ht ht' hN (e i),
    fun z => (overlap ht e z).trans hC, ?_, ?_⟩
  · apply le_trans _ hC
    have hb : (2*(N:ℝ)+1) * t ≤ 5 := by linarith
    have hm : m = (2*N+1) * (2*N+1) := by simp [m]
    rw [hm]
    push_cast
    linarith only [pow_le_pow_left₀ (by positivity) hb 2]
  · intro i
    have hs := weight_support ht (c i)
    refine ⟨weight_smooth _ _, (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) hs, hs.trans (closedBall_subset_ball (by linarith)),
      fun z => tile_le _, fun z => ?_⟩
    exact (weight_grad hK ht _ _).trans (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
  intro z hz
  exact (Equiv.sum_comp e (fun p => weight t (center N t p) z)).trans
    (sum_weight N ht (Nat.le_ceil _) hz)

end GeoCD

namespace GeoCD

open scoped Matrix Classical

def ζ : ℂ := ⟨1/2, Real.sqrt 3/2⟩

lemma ζ_sq : ζ^2 = ζ - 1 := by
  rw [pow_two]
  apply Complex.ext
  · change (1/2:ℝ)*(1/2) - (Real.sqrt 3/2)*(Real.sqrt 3/2) = 1/2 - 1
    linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · change (1/2:ℝ)*(Real.sqrt 3/2) + (Real.sqrt 3/2)*(1/2) = Real.sqrt 3/2 - 0
    ring

lemma ζ_six : ζ^6 = 1 := by
  have h : ζ^3 = -1 := by rw [pow_succ, ζ_sq, sub_mul, ← sq, ζ_sq]; ring
  rw [show 6 = 3*2 from rfl, pow_mul, h]
  norm_num

namespace VertexStar

variable {n : ℕ} {x : Fin n → X} {q Q : ℝ} {i j k l a : Fin n}

def D (u v w : X) : ℝ := (u ⨯₃ v) ⬝ᵥ w

lemma flip (u v w : X) : D u v w = - D u w v := by
  simp [D, dotProduct, cross_apply, Fin.sum_univ_succ]
  ring

lemma expansion (u v w p : X) :
    D u v w • p = D v w p • u + (-D u w p) • v + D u v p • w := by
  funext l
  fin_cases l <;> simp [D, dotProduct, cross_apply, Fin.sum_univ_succ] <;> ring

lemma bracket (u v w y p : X) :
    D u v w * D u y p + D u w y * D u v p + D u y v * D u w p = 0 := by
  have h := congrArg (fun a => (u ⨯₃ y) ⬝ᵥ a) (expansion u v w p)
  change (u ⨯₃ y) ⬝ᵥ (D u v w • p) = (u ⨯₃ y) ⬝ᵥ _ at h
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_comm (u ⨯₃ y) u, dot_self_cross] at h
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  change D u v w * D u y p = -D u w p * D u y v + D u v p * D u y w at h
  rw [flip u y w] at h
  linarith only [h]

lemma excludeCone (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (hf : face x i j k) (hd : 0 < D (x i) (x j) (x k))
    (ha : edge x i a) (aj : a ≠ j) (ak : a ≠ k)
    (hj : 0 ≤ D (x i) (x j) (x a)) (hk : D (x i) (x k) (x a) ≤ 0) : False := by
  let A := D (x j) (x k) (x a)
  let B := -D (x i) (x k) (x a)
  let C := D (x i) (x j) (x a)
  let d := D (x i) (x j) (x k)
  have hlin (z : X) : d * dot z (x a) =
      A * dot z (x i) + B * dot z (x j) + C * dot z (x k) := by
    have he := expansion (x i) (x j) (x k) (x a)
    have h : z ⬝ᵥ (d • x a) = z ⬝ᵥ (A • x i + B • x j + C • x k) := congrArg (fun p => z ⬝ᵥ p) he
    simp only [dotProduct_smul, dotProduct_add, smul_eq_mul] at h
    exact h
  obtain ⟨ij, ik, jk, z, hz, zj, zk, zi⟩ := hf
  obtain ⟨ia, w, hw, wa, ws⟩ := ha
  have wi : ∀ b, dot w (x b) ≤ dot w (x i) := by
    intro b
    by_cases h : b = i
    · exact le_of_eq (by rw [h])
    by_cases h' : b = a
    · exact le_of_eq (by rw [h', wa])
    exact (ws b h h').le
  have hza := h4.strict ij ik jk hz zj zk zi a ia.symm aj ak
  have zpos : 0 < dot z (x i) := by linarith [hx.support_pos hQ hz zi]
  have wpos : 0 < dot w (x i) := by linarith [hx.support_pos hQ hw wi]
  have hlt : A+B+C < d := by
    apply lt_of_mul_lt_mul_right _ zpos.le
    have h := hlin z
    rw [← zj, ← zk] at h
    linarith only [h, mul_lt_mul_of_pos_left hza (show 0 < d from hd)]
  have h := hlin w
  rw [← wa] at h
  have hb := mul_le_mul_of_nonneg_left (wi j) (show 0 ≤ B from neg_nonneg.mpr hk)
  have hc := mul_le_mul_of_nonneg_left (wi k) (show 0 ≤ C from hj)
  linarith only [h, hb, hc, mul_lt_mul_of_pos_right hlt wpos]

def turn (x : Fin n → X) (i j k : Fin n) :=
  face x i j k ∧ 0 < D (x i) (x j) (x k)

lemma no_triangle (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (h6 : (Finset.univ.filter (edge x i)).card = 6)
    (hjk : turn x i j k) (hkl : turn x i k l) (hlj : turn x i l j) : False := by
  have hnb : ¬ (Finset.univ.filter (edge x i)) ⊆ ({j,k,l} : Finset (Fin n)) := by
    intro h
    have hc := Finset.card_le_card h
    have hle : ({j,k,l} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by
        have h' := Finset.card_insert_le k ({l} : Finset (Fin n))
        rw [Finset.card_singleton] at h'
        omega)
    omega
  obtain ⟨a, ha, han⟩ := Finset.not_subset.mp hnb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at han
  have he := (Finset.mem_filter.mp ha).2
  have h1 := excludeCone hx hQ h4 hjk.1 hjk.2 he han.1 han.2.1
  have h2 := excludeCone hx hQ h4 hkl.1 hkl.2 he han.2.1 han.2.2
  have h3 := excludeCone hx hQ h4 hlj.1 hlj.2 he han.2.2 han.1
  have h := bracket (x i) (x j) (x k) (x l) (x a)
  by_cases hj : 0 ≤ D (x i) (x j) (x a)
  · have hk := lt_of_not_ge (h1 hj)
    have hl := lt_of_not_ge (h2 hk.le)
    linarith only [h, mul_pos hjk.2 hl, mul_nonneg hkl.2.le hj, mul_pos hlj.2 hk]
  have hj' := lt_of_not_ge hj
  have hl : D (x i) (x l) (x a) < 0 := lt_of_not_ge (fun h => h3 h hj'.le)
  have hk : D (x i) (x k) (x a) < 0 := lt_of_not_ge (fun h => h2 h hl.le)
  linarith only [h, mul_neg_of_pos_of_neg hjk.2 hl, mul_neg_of_pos_of_neg hkl.2 hj',
    mul_neg_of_pos_of_neg hlj.2 hk]

lemma succ_unique (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (hf : turn x i j k) (hg : turn x i j l) : k = l := by
  by_contra h
  exact (mul_pos hf.2 hg.2).asymm (hf.1.opposite_sign hg.1 h hx hQ h4)

lemma pred_unique (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (hf : turn x i k j) (hg : turn x i l j) : k = l := by
  by_contra h
  have hk : D (x i) (x j) (x k) < 0 := by rw [flip]; exact neg_neg_of_pos hf.2
  have hl : D (x i) (x j) (x l) < 0 := by rw [flip]; exact neg_neg_of_pos hg.2
  exact (mul_pos_of_neg_of_neg hk hl).asymm (hf.1.swap.opposite_sign hg.1.swap h hx hQ h4)

lemma single_cycle {α : Type} [Fintype α] (σ : Equiv.Perm α) (hc : Fintype.card α = 6)
    (h1 : ∀ a, a ≠ σ a) (h2 : ∀ a, a ≠ σ (σ a)) (h3 : ∀ a, a ≠ σ (σ (σ a))) :
    σ.IsCycleOn (↑(Finset.univ : Finset α) : Set α) := by
  rw [Finset.coe_univ]
  refine ⟨Set.bijOn_univ.mpr σ.bijective, ?_⟩
  intro x _ y _
  let S := fun a => ({a, σ a, σ (σ a), σ (σ (σ a))} : Finset α)
  have hs (a : α) : (S a).card = 4 := by
    simp [S, h1, h2, h3]
  have hmem (a b : α) (h : b ∈ S a) : σ.SameCycle a b := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [Equiv.Perm.sameCycle_apply_right, Equiv.Perm.SameCycle.refl]
  by_contra h
  have hd : Disjoint (S x) (S y) := by
    apply Finset.disjoint_left.mpr
    intro a ax ay
    exact h ((hmem _ _ ax).trans (hmem _ _ ay).symm)
  have hle := Finset.card_le_univ (S x ∪ S y)
  rw [Finset.card_union_of_disjoint hd, hs, hs, hc] at hle
  omega

lemma rotate {α : Type} [Fintype α] (σ : Equiv.Perm α) (hc : Fintype.card α = 6)
    (hf : σ.IsCycleOn (↑(Finset.univ : Finset α) : Set α)) :
    ∃ r : α → ℂ, (∀ j, (r j)^6 = 1) ∧ ∀ j, r (σ j) = ζ * r j := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  have ha := Finset.mem_univ a
  have he (j : α) : ∃ m : ℕ, (σ^m) a = j := by
    obtain ⟨m,-,hm⟩ := hf.exists_pow_eq ha (Finset.mem_univ j)
    exact ⟨m, hm⟩
  choose m hm using he
  refine ⟨fun j => ζ ^ (m j), ?_, ?_⟩
  · intro j
    rw [← pow_mul, mul_comm, pow_mul, ζ_six, one_pow]
  intro j
  have heq : (σ ^ (m (σ j))) a = (σ ^ (m j + 1)) a := by
    rw [hm, pow_succ', Equiv.Perm.mul_apply, hm]
  have hmod := (hf.pow_apply_eq_pow_apply ha).mp heq
  rw [Finset.card_univ, hc] at hmod
  have hz (n : ℕ) : ζ ^ n = ζ ^ (n % 6) := by
    conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, ζ_six, one_pow, mul_one]
  change ζ ^ (m (σ j)) = ζ * ζ ^ (m j)
  rw [← pow_succ', hz (m (σ j)), hz (m j + 1)]
  exact congrArg (fun n : ℕ => ζ ^ n) hmod

end VertexStar

open VertexStar in
lemma net.star {n : ℕ} {x : Fin n → X} {q Q : ℝ} (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (i : Fin n) (h6 : (Finset.univ.filter (edge x i)).card = 6) :
    ∃ r : Fin n → ℂ, (∀ j, edge x i j → (r j)^6 = 1) ∧
      ∀ j k, face x i j k → 0 < (x i ⨯₃ x j) ⬝ᵥ x k → r k = ζ * r j := by
  let S := Finset.univ.filter (edge x i)
  have hc : Fintype.card ↥S = 6 := by rw [Fintype.card_coe]; exact h6
  have hs (j : ↥S) : ∃ k : ↥S, turn x i j k := by
    have he : edge x i j := (Finset.mem_filter.mp j.2).2
    obtain ⟨k, hf, hp⟩ := (he.opposite hx hQ).1
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.swap.edge hx hQ h4⟩
    exact ⟨⟨k, hmem⟩, hf, hp⟩
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact pred_unique hx hQ h4 (hf a) (by rw [h]; exact hf b)
  let σ : Equiv.Perm ↥S := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hturn (a : ↥S) : turn x i a (σ a) := hf a
  have h1 (a : ↥S) : a ≠ σ a := fun h => (hturn a).1.2.2.1 (congrArg Subtype.val h)
  have h2 (a : ↥S) : a ≠ σ (σ a) := by
    intro h
    have ht := (hturn (σ a)).2
    rw [← h, VertexStar.flip] at ht
    exact (neg_neg_of_pos (hturn a).2).asymm ht
  have h3 (a : ↥S) : a ≠ σ (σ (σ a)) := by
    intro h
    exact no_triangle hx hQ h4 h6 (hturn a) (hturn (σ a)) (by have hlast := hturn (σ (σ a)); rw [← h] at hlast; exact hlast)
  obtain ⟨r, hr, hr'⟩ := rotate σ hc (single_cycle σ hc h1 h2 h3)
  refine ⟨fun j => if h : j ∈ S then r ⟨j,h⟩ else 1, ?_, ?_⟩
  · intro j hj
    have h : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    simp only [dite_eq_left h, hr]
  intro j k hface hpos
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface.edge hx hQ h4⟩
  have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface.swap.edge hx hQ h4⟩
  have hσ : (⟨k,hk⟩ : ↥S) = σ ⟨j,hj⟩ := Subtype.ext
    (succ_unique hx hQ h4 ⟨hface, hpos⟩ (hturn ⟨j,hj⟩))
  simp only [dite_eq_left hj, dite_eq_left hk]
  rw [hσ, hr']

end GeoCD

namespace GeoCD

open scoped Matrix

structure Tri {n : ℕ} (x : Fin n → X) where
  i : Fin n
  j : Fin n
  k : Fin n
  hf : face x i j k
  det : 0 < (x i ⨯₃ x j) ⬝ᵥ x k

variable {n : ℕ} {x : Fin n → X}

namespace Tri

def idx (T : Tri x) : Fin n × Fin n × Fin n := (T.i, T.j, T.k)

lemma idx_injective : Function.Injective (idx (x := x)) := by
  rintro ⟨i,j,k,h,d⟩ ⟨a,b,c,f,w⟩ he
  simp only [idx, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

noncomputable instance : Fintype (Tri x) := Fintype.ofInjective idx idx_injective

def verts (T : Tri x) : Finset (Fin n) := {T.i,T.j,T.k}

def pos (T : Tri x) (l : Fin n) : ℂ :=
  if l = T.i then 0 else if l = T.j then 1 else ζ


private def Matches (T : Tri x) (a b c : Fin n) :=
  face x a b c ∧ 0 < VertexStar.D (x a) (x b) (x c) ∧
    (T.pos b - T.pos a)^6 = 1 ∧ T.pos c - T.pos a = ζ * (T.pos b - T.pos a)

private lemma matches_base (T : Tri x) : T.Matches T.i T.j T.k := by
  refine ⟨T.hf, T.det, ?_, ?_⟩ <;>
    simp [pos, T.hf.1.symm, T.hf.2.1.symm, T.hf.2.2.1.symm]

private lemma Matches.cycle {T : Tri x} {a b c : Fin n} (h : T.Matches a b c) :
    T.Matches b c a := by
  have hdet : 0 < VertexStar.D (x b) (x c) (x a) := by
    unfold VertexStar.D
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation, dotProduct_comm]
    exact h.2.1
  have h1 : T.pos c - T.pos b = ζ^2 * (T.pos b - T.pos a) := by
    rw [ζ_sq]
    linear_combination h.2.2.2
  refine ⟨h.1.cycle, hdet, ?_, ?_⟩
  · rw [h1, mul_pow, h.2.2.1, ← pow_mul, show (2:ℕ)*6 = 6*2 by decide,
      pow_mul, ζ_six, one_pow, one_mul]
  have h3 : ζ^3 = -1 := by rw [pow_succ, ζ_sq, sub_mul, ← sq, ζ_sq]; ring
  rw [h1, ← mul_assoc, ← pow_succ', h3]
  ring

lemma orient (T : Tri x) {i j k : Fin n}
    (hi : i ∈ T.verts) (hj : j ∈ T.verts) (hk : k ∈ T.verts)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    face x i j k ∧ (T.pos j - T.pos i)^6 = 1 ∧
      ((0 < (x i ⨯₃ x j) ⬝ᵥ x k → T.pos k - T.pos i = ζ * (T.pos j - T.pos i)) ∧
       ((x i ⨯₃ x j) ⬝ᵥ x k < 0 → T.pos j - T.pos i = ζ * (T.pos k - T.pos i))) := by
  have horder : T.Matches i j k ∨ T.Matches i k j := by
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hi hj hk
    have hb := matches_base T
    have hc := hb.cycle
    have hd := hc.cycle
    grind
  rcases horder with h | h
  · exact ⟨h.1, h.2.2.1, fun _ => h.2.2.2, fun hn => False.elim (h.2.1.asymm hn)⟩
  have hn : VertexStar.D (x i) (x j) (x k) < 0 := by
    rw [VertexStar.flip]
    exact neg_neg_of_pos h.2.1
  refine ⟨h.1.swap, ?_, fun hp => False.elim (hn.asymm hp), fun _ => h.2.2.2⟩
  rw [h.2.2.2, mul_pow, ζ_six, h.2.2.1, one_mul]

end Tri

end GeoCD

namespace GeoCD

namespace VertexStar

lemma cyclic (u v w : X) : D u v w = D v w u := by
  unfold D
  rw [dotProduct_comm _ w, triple_product_permutation,
    dotProduct_comm]

private lemma zero12 (u v : X) : D u u v = 0 := by
  unfold D
  rw [cross_self, zero_dotProduct]

private lemma zero13 (u v : X) : D u v u = 0 := by rw [flip, zero12, neg_zero]

private lemma zero23 (u v : X) : D u v v = 0 := by rw [cyclic, zero12]

private lemma expand3 (u v w y z : X) (a b c : ℝ) :
    D y z (a • u + b • v + c • w) = a * D y z u + b * D y z v + c * D y z w := by
  simp only [D, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma expand1 (u v w y z : X) (a b c : ℝ) :
    D (a • u + b • v + c • w) y z = a * D u y z + b * D v y z + c * D w y z := by
  rw [cyclic, expand3, cyclic u, cyclic v, cyclic w]

private lemma expand2 (u v w y z : X) (a b c : ℝ) :
    D y (a • u + b • v + c • w) z = a * D y u z + b * D y v z + c * D y w z := by
  rw [cyclic, expand1, cyclic y u, cyclic y v, cyclic y w]

lemma det_coords (u v w : X) (a b c d e f g h i : ℝ) :
    D (a • u + b • v + c • w) (d • u + e • v + f • w) (g • u + h • v + i • w) =
    D u v w * (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) := by
  have h1 := cyclic u v w
  have h2 := cyclic v w u
  simp only [expand1, expand2, expand3, zero12, zero13, zero23,
    flip u w v, flip v u w, flip w v u, ← h2, ← h1]
  ring

end VertexStar

lemma ζ_norm (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * ζ‖ ^ 2 = a^2 + a*b + b^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [ζ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add, sub_zero]
  linear_combination (b^2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma ζ_det (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ)*ζ).re * ((c : ℂ) + (d : ℂ)*ζ).im -
      ((a : ℂ) + (b : ℂ)*ζ).im * ((c : ℂ) + (d : ℂ)*ζ).re =
    (Real.sqrt 3 / 2)*(a*d-b*c) := by
  simp only [ζ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

end GeoCD
end

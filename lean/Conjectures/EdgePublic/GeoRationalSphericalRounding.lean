import Mathlib
import Conjectures.EdgePublic.GeoSphereMinimizers
import Conjectures.EdgePublic.GeoExplicitNaturalGap

namespace X480

theorem point (x : Fin 3 → ℝ) (hx : ∑ i, x i * x i = 1) (M : ℕ) (hm : 1 ≤ (M:ℝ)) :
    ∃ y : Fin 3 → ℝ, (∑ i, y i * y i) = 1 ∧ (∀ j, |y j - x j| ≤ 20/(M:ℝ)) ∧
      ∀ j, ∃ (p : ℤ) (q : ℕ), 0 < q ∧ (q:ℝ) ≤ 20*(M:ℝ)^2 ∧ y j = (p:ℝ)/q := by
  have hb (i : Fin 3) : |x i| ≤ 1 := by
    have hs := Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith
  simp only [Fin.sum_univ_three] at hx
  have hm0 : 0 < (M:ℝ) := by linarith
  obtain ⟨s,hs,hx2⟩ : ∃ s : ℤ, |(s:ℝ)| = 1 ∧ (s:ℝ)*|x 2| = x 2 := by
    rcases le_total 0 (x 2) with h|h
    · exact ⟨1, by simp, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by simp [abs_of_nonpos h]⟩
  have hs2 : (s:ℝ)^2 = 1 := by rw [← sq_abs,hs]; norm_num
  let a := (M:ℝ) * x 0 / (1+|x 2|)
  let b := (M:ℝ) * x 1 / (1+|x 2|)
  let i := ⌊a⌋
  let j := ⌊b⌋
  have ht : 0 < 1 + |x 2| := by positivity
  have close (l : Fin 3) (u : ℝ) (hu : u = (M:ℝ)*x l / (1+|x 2|)) :
      |(⌊u⌋:ℝ) - u| ≤ 1 ∧ |(⌊u⌋:ℝ)^2-u^2| ≤ 3*M := by
    have h1 : |u| ≤ M := by
      rw [hu,abs_div,abs_mul,abs_of_pos hm0,abs_of_pos ht,div_le_iff₀ ht]
      exact mul_le_mul_of_nonneg_left ((hb l).trans (by simp)) hm0.le
    have h2 : |(⌊u⌋:ℝ)-u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le u,Int.lt_floor_add_one u]
    refine ⟨h2,?_⟩
    have h3 : |(⌊u⌋:ℝ)+u| ≤ 3*M := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    rw [sq_sub_sq,abs_mul]
    simpa using mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
  obtain ⟨hi,hi2⟩ := close 0 a rfl
  obtain ⟨hj,hj2⟩ := close 1 b rfl
  let D := (M:ℝ)^2 + a^2 + b^2
  have hD : D * (1+|x 2|) = 2*(M:ℝ)^2 := by
    apply mul_right_cancel₀ ht.ne'
    unfold D a b
    field_simp
    linear_combination hx + sq_abs (x 2)
  have h0 : x 0 * D = 2*(M:ℝ)*a := by
    apply mul_right_cancel₀ ht.ne'
    rw [mul_assoc,hD,mul_assoc]
    unfold a
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  have h1 : x 1 * D = 2*(M:ℝ)*b := by
    apply mul_right_cancel₀ ht.ne'
    rw [mul_assoc,hD,mul_assoc]
    unfold b
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  have h2 : x 2 * D = (s:ℝ)*(2*(M:ℝ)^2-D) := by
    calc
      _ = ((s:ℝ)*|x 2|)*D := by rw [hx2]
      _ = _ := by linear_combination (s:ℝ) * hD
  let q := ((M:ℤ)^2 + i^2 + j^2).toNat
  have hq : (q:ℝ) = (M:ℝ)^2 + (i:ℝ)^2 + (j:ℝ)^2 := by
    unfold q
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]
    push_cast
    rfl
  have hq0 : (M:ℝ)^2 ≤ q := by rw [hq]; linarith [sq_nonneg (i:ℝ),sq_nonneg (j:ℝ)]
  have hqp : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq0
  have hd : |(q:ℝ) - D| ≤ 6*M := by
    rw [hq]
    unfold D i j
    rw [abs_le] at hi2 hj2 ⊢
    constructor <;> linarith
  have hqu : (q:ℝ) ≤ 20*(M:ℝ)^2 := by
    have hD' : D ≤ 2*(M:ℝ)^2 := by
      have hp : 0 ≤ D := by unfold D; positivity
      nlinarith [mul_nonneg hp (abs_nonneg (x 2))]
    nlinarith [(abs_le.mp hd).2]
  let p : Fin 3 → ℤ := ![2*(M:ℤ)*i,2*(M:ℤ)*j,s*(2*(M:ℤ)^2-(q:ℤ))]
  let y := fun l => (p l:ℝ) / (q:ℝ)
  have hnum (l : Fin 3) : |(p l:ℝ) - x l * D| ≤ 6*M := by
    fin_cases l
    · change |((2*(M:ℤ)*i:ℤ):ℝ) - x 0 * D| ≤ _
      push_cast
      rw [h0,← mul_sub,abs_mul,abs_of_pos (show 0 < 2*(M:ℝ) by positivity)]
      exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*(M:ℝ))).trans (by linarith)
    · change |((2*(M:ℤ)*j:ℤ):ℝ) - x 1 * D| ≤ _
      push_cast
      rw [h1,← mul_sub,abs_mul,abs_of_pos (show 0 < 2*(M:ℝ) by positivity)]
      exact (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*(M:ℝ))).trans (by linarith)
    · change |((s*(2*(M:ℤ)^2-(q:ℤ)):ℤ):ℝ) - x 2 * D| ≤ _
      push_cast
      rw [h2,← mul_sub,abs_mul,hs,one_mul,sub_sub_sub_cancel_left,abs_sub_comm]
      exact hd
  refine ⟨y,?_,?_,fun l => ⟨p l,q,by exact_mod_cast hqp,hqu,rfl⟩⟩
  · simp [y,p,Fin.sum_univ_three]
    field_simp
    rw [hq]
    linear_combination ((M:ℝ)^2-(i:ℝ)^2-(j:ℝ)^2)^2 * hs2
  · intro l
    have he : |x l * D - x l * (q:ℝ)| ≤ 6*M := by
      rw [← mul_sub,abs_mul,abs_sub_comm]
      simpa using mul_le_mul (hb l) hd (abs_nonneg _) (by norm_num)
    have htotal := (abs_sub_le (p l:ℝ) (x l * D) (x l * q)).trans (add_le_add (hnum l) he)
    unfold y
    rw [div_sub' hqp.ne',mul_comm (q:ℝ) (x l),abs_div,abs_of_pos hqp,div_le_div_iff₀ hqp hm0]
    nlinarith [mul_le_mul_of_nonneg_right htotal hm0.le]

end X480

namespace X480

theorem bounds (n m : ℕ) (hn : 2 ≤ n) :
    let u := (2:ℝ)^m
    let M := ((10^8*n^4*2^m : ℕ):ℝ)
    let g := 1/(20*Real.sqrt (n:ℝ))
    1 ≤ M ∧ 20*M^2 ≤ ((n:ℝ)*u)^70 ∧ 0 < g ∧ ∀ (s r d : ℝ),
      s = 0 ∨ s = 1 → 1/(10*Real.sqrt (n:ℝ)) ≤ r → |d-r| ≤ 120/M →
      g ≤ d ∧ (let kernel := fun s r : ℝ =>
          if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
        kernel s d ≤ kernel s r + 1/(20*u*(n:ℝ)^2)) := by
  intro u M g
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hu0 : 0 < u := by linarith
  have hM : M = 10^8*(n:ℝ)^4*u := by dsimp [M,u]; push_cast; norm_num
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn1)) hu
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨hM1, ?_, hg, ?_⟩
  · have hn2u : 2 ≤ (n:ℝ)*u := hn2.trans (le_mul_of_one_le_right hn0.le hu)
    have hp : (20:ℝ) * (10^8)^2 ≤ ((n:ℝ)*u)^62 := by
      exact (show (20:ℝ) * (10^8)^2 ≤ 2^62 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hn2u _)
    rw [hM, show 70 = 62+8 from rfl, pow_add]
    calc
      _ = (20:ℝ) * (10^8)^2 * ((n:ℝ)^8*u^2) := by ring
      _ ≤ ((n:ℝ)*u)^62 * ((n:ℝ)^8*u^8) := by
        exact mul_le_mul hp (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide))
          (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow (n:ℝ) u 8]
  intro s r d hs hr hd
  let t := 1/(20*(n:ℝ))
  let e := 1/(20*u*(n:ℝ)^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he1 : e ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 20*u*(n:ℝ)^2)).mpr
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hn1)
  have htg : t ≤ g := by
    apply one_div_le_one_div_of_le (by positivity : 0 < 20*Real.sqrt (n:ℝ))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hn1)) (by norm_num)
  have hgr : 2*g ≤ r := by
    rw [show 2*g = 1 / (10 * Real.sqrt (n:ℝ)) by unfold g; ring]
    exact hr
  have hred : 120 / M ≤ t^2*e := by
    rw [hM]
    unfold t e
    field_simp
    norm_num
  have hrd : r-d ≤ t^2*e :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact hd.trans hred)
  have ht2 : t^2 ≤ t := by nlinarith
  have hgd : g ≤ d := by
    have hh := (mul_le_of_le_one_right (sq_nonneg t) he1).trans (ht2.trans htg)
    linarith
  have hd0 := hg.trans_le hgd
  have hr0 : 0 < r := by linarith
  refine ⟨hgd, ?_⟩
  rcases hs with rfl | rfl
  · simp only [lt_self_iff_false, ite_false, ite_true]
    change -Real.log d ≤ -Real.log r + e
    have hle : r - d ≤ d * e :=
      hrd.trans (mul_le_mul_of_nonneg_right (ht2.trans (htg.trans hgd)) he.le)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr0 hd0)
    rw [Real.log_div hr0.ne' hd0.ne'] at hlog
    have hdv : r/d ≤ e+1 := (div_le_iff₀ hd0).mpr (by linarith)
    linarith
  · have hle : r - d ≤ d*r*e := by
      apply hrd.trans
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (htg.trans hgd) (by linarith) ht.le hd0.le) he.le
    simp only [zero_lt_one, ite_true, Real.rpow_neg_one]
    change d⁻¹ ≤ r⁻¹ + e
    field_simp
    linarith

end X480

namespace X480

theorem chordDiff (x y a b : Fin 3 → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (h : ∀ j, |a j - x j| ≤ 20 / M) (k : ∀ j, |b j - y j| ≤ 20 / M) :
    let chord := fun s t : Fin 3 → ℝ => Real.sqrt (∑ i, (s i - t i)^2)
    |chord a b - chord x y| ≤ 120/M := by
  intro chord
  let E : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  have he (p q : Fin 3 → ℝ) : chord p q = dist (E p) (E q) := by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, E, chord]
  have hpos : 0 < M := by linarith
  have hb (p q : Fin 3 → ℝ) (hh : ∀ j, |p j - q j| ≤ 20 / M) :
      dist (E p) (E q) ≤ 60/M := by
    rw [← he, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : Fin 3, (20/M)^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hh j) _
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        norm_num
  have h1 := hb a x h
  have h2 := hb b y k
  rw [he, he, abs_le, show (120:ℝ)/M = 60/M + 60/M by ring]
  constructor
  · have hl := dist_triangle4_right (E x) (E y) (E a) (E b)
    rw [dist_comm (E x) (E a), dist_comm (E y) (E b)] at hl
    linarith
  · linarith [dist_triangle4_right (E a) (E b) (E x) (E y)]

end X480

theorem Conjectures.EdgePublic.GeoRationalSphericalRounding : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

∃ K : ℕ, ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ,
 let u := (2:ℝ)^m
 ∃ x, good n x ∧ (∀ i j, i ≠ j → 1/(20*Real.sqrt (n:ℝ)) ≤ chord (x i) (x j)) ∧
 (∀ i j, ∃ (p : ℤ) (q : ℕ), 0 < q ∧ (q:ℝ) ≤ ((n:ℝ)*u)^K ∧ x i j = (p:ℝ)/q) ∧
 ∀ y, good n y → cost s n x ≤ cost s n y + 1/(20*u))) := by
  classical
  intro X dot sphere chord good kernel cost _opt
  refine ⟨70, ?_⟩
  intro s hs n hn m u
  have hs0 : 0 ≤ s := by rcases hs with rfl|rfl <;> norm_num
  have hs2 : s < ((2:ℕ):ℝ) := by rcases hs with rfl|rfl <;> norm_num
  obtain ⟨x, ⟨h1,h2⟩,h3⟩ := (Conjectures.EdgePublic.GeoSphereMinimizers 2
    le_rfl s (by linarith) hs2 n hn).1
  have optx : _opt s n x := by
    refine ⟨⟨?_,h2 hs0⟩,?_⟩
    · intro i
      simpa only [sphere,dot,pow_two] using h1 i
    · intro y hy
      refine h3 y ⟨?_,fun _ => hy.2⟩
      intro i
      simpa only [sphere,dot,pow_two] using hy.1 i
  have sep := Conjectures.EdgePublic.GeoExplicitNaturalGap s hs n hn x optx
  let M : ℕ := 10^8*n^4*2^m
  let g := 1/(20*Real.sqrt (n:ℝ))
  obtain ⟨hm,hden,hg,hb⟩ := X480.bounds n m hn
  choose y hy using fun i => X480.point (x i) (optx.1.1 i) M hm
  let E := 1/(20*u*(n:ℝ)^2)
  have aux (i j : Fin n) (h : i ≠ j) :
      g ≤ chord (y i) (y j) ∧ kernel s (chord (y i) (y j)) ≤ kernel s (chord (x i) (x j)) + E :=
    hb s (chord (x i) (x j)) (chord (y i) (y j)) hs (sep i j h)
      (X480.chordDiff (x i) (x j) (y i) (y j) M hm (hy i).2.1 (hy j).2.1)
  refine ⟨y,⟨fun i => (hy i).1,?_⟩,fun i j h => (aux i j h).1,?_,?_⟩
  · intro i j e
    by_contra h
    have hh := (aux i j h).1
    rw [e] at hh
    exact (not_le_of_gt hg) (by simpa only [chord,sub_self,zero_pow (show 2 ≠ 0 by decide),
      Finset.sum_const_zero,Real.sqrt_zero] using hh)
  · intro i j
    obtain ⟨p,q,hq,hb',hv⟩ := (hy i).2.2 j
    exact ⟨p,q,hq,hb'.trans hden,hv⟩
  · intro z hz
    refine le_trans ?_ (add_le_add_left (optx.2 z hz) _)
    let f := fun (z : Fin n → X) (i j : Fin n) =>
      if i = j then (0:ℝ) else kernel s (chord (z i) (z j))
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc
      cost s n y ≤ ∑ i, ∑ j, (f x i j + E) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        change f y i j ≤ f x i j + E
        by_cases h : i = j
        · simp only [f,ite_eq_left h,zero_add]
          unfold E u
          positivity
        · simp only [f,ite_eq_right h]
          exact (aux i j h).2
      _ = cost s n x + 1/(20*u) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        congr 1
        unfold E
        field_simp

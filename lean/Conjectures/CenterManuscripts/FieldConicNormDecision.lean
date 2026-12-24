import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/- A coefficient-box version of the reflection descent for quadratic forms
   (Cassels, Bounds for the least solutions of homogeneous quadratic equations, 1955). We approximate a single rational multiple of
   all power-basis coordinates simultaneously. A common scale on the ternary
   multiplication table keeps the reflected point in the coordinate lattice.
   No hypotheses about principal ideals or number-field embeddings are needed. -/

namespace RationalMesh
variable {m : ℕ}

def cell (m : ℕ) (hm : 0 < m) (x : ℚ) : Fin m :=
  ⟨⌊Int.fract x * m⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))).mpr
    exact (mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one _))⟩

lemma close (hm : 0 < m) {x y : ℚ} (h : cell m hm x = cell m hm y) :
    |Int.fract x - Int.fract y| < 1/(m:ℚ) := by
  have he : ⌊Int.fract x * m⌋₊ = ⌊Int.fract y * m⌋₊ := congrArg Fin.val h
  have h₁ := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg m))
  have h₂ := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg m))
  have h₃ := Nat.lt_floor_add_one (Int.fract x * m)
  have h₄ := Nat.lt_floor_add_one (Int.fract y * m)
  rw [← he] at h₂ h₄
  rw [lt_div_iff₀ (by positivity : (0:ℚ) < m),← abs_of_pos (Nat.cast_pos.mpr hm : (0:ℚ) < m),
    ← abs_mul,abs_lt]
  constructor <;> linarith

def limit (m n : ℕ) := 2*m^n+1

lemma approx {I : Type} [Fintype I] (hm : 0 < m) (x : I → ℚ) :
    ∃ (t : ℚ) (y : I → ℤ), 1/(limit m (Fintype.card I) : ℚ) ≤ t ∧ t ≤ 1/2 ∧
    ∀ i, |(y i : ℚ) - t * x i| < 1/(m : ℚ) := by
  classical
  let n := Fintype.card I
  let A := m^n
  let B : ℚ := limit m n
  have hB : B = 2 * (A:ℚ) + 1 := by simp [B,limit,A]
  have hb : 0 < B := by rw [hB]; positivity
  let r (j : Fin (A+1)) (i : I) := (j.val:ℚ) / B * x i
  let c (j : Fin (A+1)) (i : I) := cell m hm (r j i)
  have hcard : Fintype.card (I → Fin m) < Fintype.card (Fin (A+1)) := by
    simp [A,n]
  obtain ⟨j,k,hne,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c hcard
  obtain ⟨j,k,hjk,hc⟩ : ∃ j k : Fin (A+1), k.val < j.val ∧ c j = c k := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k,j,h,hc.symm⟩
    · exact ⟨j,k,h,hc⟩
  let t := ((j.val:ℚ) - k.val) / B
  have hk : (k.val:ℚ) + 1 ≤ j.val := by exact_mod_cast hjk
  have hj : (j.val:ℚ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  refine ⟨t,fun i => ⌊r j i⌋ - ⌊r k i⌋,?_,?_,?_⟩
  · change 1/B ≤ _ / B
    exact (div_le_div_iff_of_pos_right hb).mpr (by linarith)
  · apply (div_le_iff₀ hb).mpr
    linarith [Nat.cast_nonneg (α := ℚ) k.val]
  intro i
  have h := close hm (x := r k i) (y := r j i) (congrFun hc.symm i)
  rw [← (show Int.fract (r k i) - Int.fract (r j i) =
      (((⌊r j i⌋ - ⌊r k i⌋ : ℤ) : ℚ) - t * x i) by
    simp only [Int.fract,Int.cast_sub,t,r]
    ring)]
  exact h
end RationalMesh

namespace CasselsBox

variable {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
abbrev Frame (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] := Module.Basis (Fin n) ℚ K

def Box (p : Frame n K) (z : Bool) (B : ℚ) (x : K) :=
  ∀ i, |p.equivFun x i| ≤ B ∧ (z = true → ∃ k : ℤ, p.equivFun x i = k)

variable {p : Frame n K} {z : Bool} {B C H : ℚ} {x y d : K}

lemma Box.neg (h : Box p z B x) : Box p z B (-x) := by
  intro i
  rw [map_neg,Pi.neg_apply,abs_neg]
  refine ⟨(h i).1,?_⟩
  intro e
  obtain ⟨k,hk⟩ := (h i).2 e
  exact ⟨-k,by simp [hk]⟩

lemma Box.add (h : Box p z B x) (k : Box p z C y) : Box p z (B+C) (x+y) := by
  intro i
  rw [map_add,Pi.add_apply]
  refine ⟨(abs_add_le ..).trans (add_le_add (h i).1 (k i).1),?_⟩
  intro e
  obtain ⟨r,hr⟩ := (h i).2 e
  obtain ⟨s,hs⟩ := (k i).2 e
  exact ⟨r+s,by simp [hr,hs]⟩

lemma Box.weak (h : Box p true B x) (z : Bool) : Box p z B x :=
  fun i => ⟨(h i).1,fun _ => (h i).2 rfl⟩

lemma Box.mono (h : Box p z B x) (e : B ≤ C) : Box p z C x :=
  fun i => ⟨(h i).1.trans e,(h i).2⟩

lemma Box.sum {I : Type} [Fintype I] {y : I → K} (h : ∀ i, Box p z B (y i)) :
    Box p z (Fintype.card I * B) (∑ i, y i) := by
  intro j
  rw [map_sum,Finset.sum_apply]
  constructor
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (h i j).1))
  intro e
  choose t ht using fun i => (h i j).2 e
  exact ⟨∑ i, t i,by simp [ht]⟩

lemma Box.smul {r : ℚ} (hx : Box p z H x) (hr : |r| ≤ B)
    (hi : z = true → ∃ a : ℤ, r = a) : Box p z (B*H) (r • x) := by
  intro i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
  refine ⟨mul_le_mul hr (hx i).1 (abs_nonneg _) ((abs_nonneg _).trans hr),?_⟩
  intro e
  obtain ⟨a,ha⟩ := hi e
  obtain ⟨k,hk⟩ := (hx i).2 e
  exact ⟨a*k,by simp [ha,hk]⟩

lemma Box.expand (hx : Box p z B x) (hd : ∀ i, Box p z H (d * p i)) :
    Box p z (n * (B * H)) (d*x) := by
  have h (i) := (hd i).smul (hx i).1 (hx i).2
  have hh := Box.sum h
  rw [Fintype.card_fin] at hh
  have e : d * x = ∑ i, p.equivFun x i • (d*p i) := by
    conv => lhs; rw [← p.sum_repr x,Finset.mul_sum]
    simp only [mul_smul_comm,p.equivFun_apply]
  rwa [e]

def Table (p : Frame n K) (H : ℚ) (d : K) :=
  ∀ i j k, Box p true H (d * p i * p j * p k)

lemma Table.neg (ht : Table p H d) : Table p H (-d) := by
  intro i j k
  simpa only [neg_mul] using (ht i j k).neg

lemma Table.apply {r : K} {D : ℚ} (ht : Table p H d)
    (hx : Box p z B x) (hy : Box p z C y) (hr : Box p z D r) :
    Box p z ((n:ℚ)^3 * H * B * C * D) (d*x*y*r) := by
  have h (i j) := Box.expand hr (d := d * p i * p j) (fun k => (ht i j k).weak z)
  have k (i) (j) : Box p z (n * (D*H)) (d * r * p i * p j) := by
    rw [show d*r*p i*p j = d*p i*p j*r by ring]
    exact h i j
  have h' (i) := Box.expand hy (d := d*r*p i) (k i)
  have k' (i) : Box p z (n * (C * (n * (D*H)))) (d*r*y*p i) := by
    rw [show d*r*y*p i = d*r*p i*y by ring]
    exact h' i
  rw [show d*x*y*r = d*r*y*x by ring]
  exact (Box.expand hx k').mono (by apply le_of_eq; ring)

variable {I : Type} [Fintype I]
abbrev Vec (I K : Type) := I → K
def form (a x y : Vec I K) := ∑ i, a i * x i * y i
def reflect (D : K) (a x y : Vec I K) : Vec I K :=
  fun i => D * (form a y y * x i - 2 * form a x y * y i)

def Sized (p : Frame n K) (z : Bool) (H : ℚ) (x : Vec I K) := ∀ i, Box p z H (x i)

variable {a u v : Vec I K} {D : K}

lemma form_box (ht : ∀ i, Table p H (D * a i)) (hx : Sized p z B u)
    (hy : Sized p z C v) {L : ℚ} (hr : Box p z L x) :
    Box p z (Fintype.card I * ((n:ℚ)^3 * H * B * C * L)) (D*form a u v*x) := by
  unfold form
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Box.sum
  intro i
  rw [← mul_assoc,← mul_assoc]
  exact (ht i).apply (hx i) (hy i) hr

lemma reflected_box (ht : ∀ i, Table p H (D * a i)) (hx : Sized p z B u)
    (hy : Sized p z C v) :
    Sized p z (3 * Fintype.card I * (n:ℚ)^3 * H * B * C^2) (reflect D a u v) := by
  intro i
  have h := form_box ht hy hy (hx i)
  have k := (form_box ht hx hy (hy i)).neg
  rw [show reflect D a u v i = D*form a v v*u i + -(D*form a u v*v i) +
      -(D*form a u v*v i) by unfold reflect; ring]
  exact ((h.add k).add k).mono (le_of_eq (by ring))

omit [Algebra ℚ K] in
lemma symm (a x y : Vec I K) : form a x y = form a y x := by
  unfold form
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Algebra ℚ K] in
lemma linear (a x y w : Vec I K) (r s : K) :
    form a (fun i => r*x i+s*y i) w = r * form a x w + s * form a y w := by
  unfold form
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Algebra ℚ K] in
lemma across (D : K) (a x y w : Vec I K) :
    form a (reflect D a x y) w =
      D * (form a y y * form a x w - 2 * form a x y * form a y w) := by
  have h : reflect D a x y = fun i => D * form a y y * x i + (-2*D*form a x y)*y i := by
    funext i
    unfold reflect
    ring
  rw [h,linear]
  ring

omit [Algebra ℚ K] in
lemma isotropic (D : K) (hu : form a u u = 0) (v : Vec I K) :
    form a (reflect D a u v) (reflect D a u v) = 0 := by
  rw [across,symm a u (reflect D a u v),symm a v (reflect D a u v),across,across,hu,symm a v u]
  ring

omit [Algebra ℚ K] in
lemma nonzero (hD : D ≠ 0) (hu : u ≠ 0) (hv : form a v v ≠ 0) :
    reflect D a u v ≠ 0 := by
  intro h
  have he : form a (reflect D a u v) v = 0 := by rw [h]; simp [form]
  rw [across] at he
  have hz : form a u v = 0 := by
    apply (mul_eq_zero.mp (show form a u v * form a v v = 0 from ?_)).resolve_right hv
    linear_combination -(mul_eq_zero.mp he).resolve_left hD
  apply hu
  funext i
  have k := congrFun h i
  simpa [reflect,hz,hD,hv] using k

omit [Algebra ℚ K] in
lemma translate (D : K) (hu : form a u u = 0) (v : Vec I K) (t : K) :
    reflect D a u (fun i => v i-t*u i) = reflect D a u v := by
  let y : Vec I K := fun i => v i - t * u i
  have hl (w : Vec I K) : form a y w = form a v w - t*form a u w := by
    simpa only [one_mul,neg_mul,sub_eq_add_neg,y] using linear a v u w 1 (-t)
  have h : form a u y = form a u v := by
    rw [symm,hl,hu,mul_zero,sub_zero,symm]
  have k : form a y y = form a v v - 2*t*form a u v := by
    rw [hl,h,symm a v y,hl]
    ring
  funext i
  change D*(form a y y*u i - 2*form a u y*y i) = _
  rw [k,h]
  unfold y reflect
  ring

def sample (r n H : ℕ) := 3*r*n^3*H + 4
def ceiling (r n H : ℕ) := RationalMesh.limit (sample r n H) (r*n)

lemma mesh_bound (r n H : ℕ) : 1 / (sample r n H : ℚ) ≤ 1/4 := by
  have h : (4:ℚ) ≤ sample r n H := by simp [sample]; positivity
  exact one_div_le_one_div_of_le (by norm_num) h

lemma shrinks {T : ℕ} (hT : 0 < T) (r n H : ℕ) :
    3*(r:ℚ)*n^3*H*T*(1/(sample r n H : ℚ))^2 < T := by
  let b : ℚ := 3*(r:ℚ)*n^3*H
  have hb : 0 ≤ b := by unfold b; positivity
  have he : (sample r n H : ℚ) = b+4 := by simp [sample,b]
  change b * T * _ < _
  rw [he,one_div,inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  rw [mul_comm b]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  nlinarith [sq_nonneg b]

lemma simultaneous (p : Frame n K) (x : Vec I K) :
    ∃ d H : ℕ, 0 < d ∧ Sized p true H (fun i => (d:K)*x i) := by
  classical
  let c (i : I × Fin n) := p.equivFun (x i.1) i.2
  let d := ∏ i, (c i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => Rat.den_pos _
  have h (i : I × Fin n) : ∃ r : ℤ, (d:ℚ) * c i = r := by
    obtain ⟨k,hk⟩ := show (c i).den ∣ d from Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    refine ⟨k*(c i).num,?_⟩
    rw [hk,Nat.cast_mul,mul_comm ((c i).den:ℚ) (k:ℚ),mul_assoc,Rat.den_mul_eq_num]
    simp
  choose w hw using h
  let H := Finset.univ.sup (fun i => (w i).natAbs)
  refine ⟨d,H,hd,?_⟩
  intro i j
  have h₁ : p.equivFun ((d:K)*x i) j = (w (i,j) : ℚ) := by
    rw [← hw]
    have sm : (d:K)*x i = (d:ℚ) • x i := by rw [Algebra.smul_def,map_natCast]
    rw [sm,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [h₁]
  refine ⟨?_,fun _ => ⟨_,rfl⟩⟩
  have h₂ : (w (i,j)).natAbs ≤ H := Finset.le_sup
    (f := fun k => (w k).natAbs) (Finset.mem_univ _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.natCast_natAbs (w (i,j)) ▸
    (Nat.cast_le.mpr h₂ : (((w (i,j)).natAbs):ℤ) ≤ H)

omit [Fintype I] in
lemma strictly_smaller {T : ℕ} (hT : T > 0)
    (h : ∀ i j, |p.equivFun (u i) j| < T) (hi : Sized p true B u) :
    Sized p true (↑(T-1 : ℕ)) u := by
  intro i j
  obtain ⟨k,hk⟩ := (hi i j).2 rfl
  refine ⟨?_,(hi i j).2⟩
  have h' := h i j
  rw [hk,← Int.cast_abs] at h' ⊢
  have g : |k| < (T:ℤ) := by exact_mod_cast h'
  have : |k| ≤ ((T-1 : ℕ) : ℤ) := by omega
  exact_mod_cast this

lemma approximation {T H : ℕ} (hu : Sized p true T u)
    (ht : ceiling (Fintype.card I) n H < T) :
    ∃ (v : Vec I K) (t : ℚ), Sized p true (↑(T-1 : ℕ)) v ∧
      Sized p false (1/(sample (Fintype.card I) n H : ℚ))
        (fun i => v i - algebraMap ℚ K t * u i) ∧
      (v = 0 → Sized p true (↑(T-1 : ℕ)) u) := by
  let r := Fintype.card I
  let m := sample r n H
  let A := ceiling r n H
  have hm : 0 < m := by unfold m sample; omega
  have ha : (0:ℚ) < A := by unfold A ceiling RationalMesh.limit; positivity
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) ht
  obtain ⟨t,y,h₁,h₂,h₃⟩ := RationalMesh.approx hm
    (fun ij : I × Fin n => p.equivFun (u ij.1) ij.2)
  rw [Fintype.card_prod,Fintype.card_fin] at h₁
  have hl : 1/(A:ℚ) ≤ t := h₁
  have hp : 0 < t := lt_of_lt_of_le (by positivity) hl
  let v : Vec I K := fun i => p.equivFun.symm (fun j => (y (i,j) : ℚ))
  have hv (i : I) (j : Fin n) : p.equivFun (v i) j = y (i,j) := by simp only [v,LinearEquiv.apply_symm_apply]
  have err (i : I) (j : Fin n) : |p.equivFun (v i) j - t * p.equivFun (u i) j| < 1/(m:ℚ) := by
    rw [hv]
    exact h₃ (i,j)
  have he (i : I) (j : Fin n) := (err i j).trans_le (mesh_bound r n H)
  have less (i : I) (j : Fin n) : |p.equivFun (v i) j| < T := by
    have h : |t * p.equivFun (u i) j| ≤ (1/2 : ℚ) * T := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul h₂ (hu i j).1 (abs_nonneg _) (by norm_num)
    have h1 : (1:ℚ) ≤ T := by exact_mod_cast hT
    have hh := abs_sub_abs_le_abs_sub (p.equivFun (v i) j) (t * p.equivFun (u i) j)
    linarith [he i j]
  refine ⟨v,t,strictly_smaller (B := T) hT less (fun i j => ⟨(less i j).le,
    fun _ => ⟨_,hv i j⟩⟩),?_,?_⟩
  · intro i j
    dsimp only
    rw [← Algebra.smul_def,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨(err i j).le,by simp⟩
  intro h
  apply strictly_smaller hT _ hu
  intro i j
  have k := he i j
  simp only [h,Pi.zero_apply,map_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hp] at k
  have hA : (A:ℚ) < T := by exact_mod_cast ht
  have h1 : 1 ≤ t * (T:ℚ) := (div_le_iff₀ ha).mp hl |>.trans
    (mul_le_mul_of_nonneg_left hA.le hp.le)
  exact (mul_lt_mul_iff_of_pos_left hp).mp (by linarith)

def hasZero (a : Vec I K) := ∃ u, u ≠ 0 ∧ form a u u = 0

lemma integral_zero [CharZero K] (p : Frame n K) (ha : hasZero a) :
    ∃ T : ℕ, ∃ u, u ≠ 0 ∧ form a u u = 0 ∧ Sized p true T u := by
  obtain ⟨u,hu,h⟩ := ha
  obtain ⟨d,T,hd,ht⟩ := simultaneous p u
  let y : Vec I K := fun i => (d:K) * u i
  refine ⟨T,y,?_,?_,ht⟩
  · intro e
    apply hu
    funext i
    have hh : (d:K) * u i = 0 := congrFun e i
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
  · have he : form a y y = (d:K)^2 * form a u u := by
      unfold form y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he,h,mul_zero]

/-- A finite coordinate search for isotropy in any finite number of variables.
The only input bound concerns coefficients times three basis vectors. -/
theorem small_zero [CharZero K] {H : ℕ} (hD : D ≠ 0) (ht : ∀ i, Table p H (D * a i))
    (ha : hasZero a) :
    ∃ u, u ≠ 0 ∧ form a u u = 0 ∧ Sized p true (ceiling (Fintype.card I) n H) u := by
  classical
  obtain ⟨T,⟨u,hu,hq,hs⟩,hmin⟩ := Nat.findX (integral_zero p ha)
  by_cases h : T ≤ ceiling (Fintype.card I) n H
  · exact ⟨u,hu,hq,fun i => (hs i).mono (by exact_mod_cast h)⟩
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) (not_le.mp h)
  have bad := hmin (T-1) (by omega)
  obtain ⟨v,t,hv,he,h0⟩ := approximation hs (not_le.mp h)
  have hv' : v ≠ 0 := fun e => bad ⟨u,hu,hq,h0 e⟩
  have hn : form a v v ≠ 0 := fun e => bad ⟨v,hv',e,hv⟩
  exfalso
  refine bad ⟨reflect D a u v,nonzero hD hu hn,isotropic D hq v,
    strictly_smaller hT ?_ (reflected_box ht hs hv)⟩
  have r := reflected_box ht (fun i => (hs i).weak false) he
  rw [translate D hq v (algebraMap ℚ K t)] at r
  exact fun i j => (r i j).1.trans_lt (shrinks hT _ _ H)

end CasselsBox

namespace ConicDrop
open CasselsBox FieldSysCommon RootC Polynomial

variable {K : Type} [Field K] [NumberField K]

def valid (a : K) (l : A) :=
  minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤

def width (l : A) := (canon (l,[])).length

def disk (H : ℕ) := (ints H).map (fun z : ℤ => (z:ℚ))
def within (l : A) (H : ℕ) (v : A) :=
  (canon (l,v)).all fun x => (disk H).any (fun t => decide (x = t))
def choices (l : A) (H : ℕ) := words (disk H) (width l)

lemma disk_iff (H : ℕ) (x : ℚ) :
    x ∈ disk H ↔ |x| ≤ H ∧ (true = true → ∃ a : ℤ, x = a) := by
  rw [disk,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨?_,fun _ => ⟨z,rfl⟩⟩
    rw [← Int.cast_abs]
    exact_mod_cast (ints_iff H z).mp hz
  rintro ⟨hx,h⟩
  obtain ⟨z,rfl⟩ := h rfl
  refine ⟨z,(ints_iff H z).mpr ?_,rfl⟩
  rw [← Int.cast_abs] at hx
  exact_mod_cast hx

variable {a : K} {l : A} {p : PowerBasis ℚ K}
variable (hl : minpoly ℚ a = pol l) (hp : p.gen = a)

include hp in
lemma value_word (w : Fin p.dim → ℚ) : val a (List.ofFn w) = p.basis.equivFun.symm w := by
  rw [RootC.vals,Module.Basis.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,p.basis_eq_pow,hp]

include hp hl in
lemma length_word (v : A) : (canon (l,v)).length = p.dim := by
  rw [(canon_spec a hl v).2,← hl,← hp,p.natDegree_minpoly]

include hp hl in
lemma normal_word (v : A) :
    canon (l,v) = List.ofFn (p.basis.equivFun (val a v)) := by
  have h : ∃ w : Fin p.dim → ℚ, List.ofFn w = canon (l,v) := by
    generalize ht : p.dim = d
    have hh := length_word hl hp v
    rw [ht] at hh
    rw [← hh]
    exact ⟨(canon (l,v)).get,List.ofFn_get _⟩
  obtain ⟨w,hw⟩ := h
  have he := value_word hp w
  rw [hw,(canon_spec a hl v).1] at he
  rw [he,p.basis.equivFun.apply_symm_apply,hw]

include hp hl in
lemma within_iff (H : ℕ) (v : A) :
    within l H v = true ↔ Box p.basis true H (val a v) := by
  rw [within,normal_word hl hp,List.all_eq_true]
  simp only [List.any_eq_true,decide_eq_true_eq, List.mem_ofFn]
  constructor
  · intro h i
    obtain ⟨_,hk,he⟩ := h _ ⟨i,rfl⟩
    exact (disk_iff _ _).mp (he.symm ▸ hk)
  rintro h x ⟨i,rfl⟩
  exact ⟨_,(disk_iff _ _).mpr (h i),rfl⟩

include hp hl in
lemma code_exists (H : ℕ) {x : K} (h : Box p.basis true H x) :
    ∃ v ∈ choices l H, val a v = x := by
  refine ⟨List.ofFn (p.basis.equivFun x),?_,?_⟩
  · rw [choices,width,length_word hl hp,words_iff,List.length_ofFn]
    refine ⟨le_rfl,?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact (disk_iff H _).mpr (h i)
  · rw [value_word hp,p.basis.equivFun.symm_apply_apply]

abbrev Task := A × A × A
abbrev Cert := ℕ × ℕ

@[simp] lemma empty (a : K) : val a [] = 0 := by simp [val,FieldSysCommon.pol]

def neg (x : A) := mulA [-1] x
def coeff (t : Task) : Fin 3 → A := ![[1],neg t.2.1,neg t.2.2]
noncomputable def weights (a : K) (t : Task) : Vec (Fin 3) K := fun i => val a (coeff t i)
def entries (t : Task) : List A := [[1],neg t.2.1,neg t.2.2]

lemma weight_eq (a : K) (b c : A) :
    weights a (l,b,c) = ![1,-val a b,-val a c] := by
  funext i
  fin_cases i <;> simp [weights,coeff,neg,val_mulA,val_cons]

lemma entries_eq (t : Task) : entries t = List.ofFn (coeff t) := by
  simp [entries,List.ofFn_succ,coeff]

def triple (d : ℕ) (v : A) (i : ℕ) := mulA (mulA [(d:ℚ)] v) (powA [0,1] i)
def check (t : Task) (w : Cert) :=
  decide (0 < w.1) && (entries t).all fun v =>
    (List.range (3 * width t.1)).all fun i => within t.1 w.2 (triple w.1 v i)

lemma triple_val (a : K) (d : ℕ) (v : A) (i : ℕ) :
    val a (triple d v i) = (d:K) * val a v * a ^ i := by
  simp [triple,val_mulA,val_powA,val_cons]

variable {t : Task}
include hp in
lemma checked (ha : valid a t.1) (w : Cert) :
    check t w = true ↔ 0 < w.1 ∧
      ∀ i, ∀ j < 3*p.dim, Box p.basis true w.2 ((w.1:K)*weights a t i*a^j) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,entries_eq,List.all_eq_true,
    List.mem_ofFn,List.mem_range,width,length_word ha.1 hp,within_iff ha.1 hp,triple_val]
  simp [weights]

include hp in
lemma sound (ha : valid a t.1) {w : Cert} (hw : check t w = true) :
    ∀ i, Table p.basis w.2 ((w.1:K)*weights a t i) := by
  have h := ((checked hp ha w).mp hw).2
  intro i j k r
  rw [p.basis_eq_pow,p.basis_eq_pow,p.basis_eq_pow,hp,mul_assoc _ (a^j.val),
    ← pow_add,mul_assoc _ (a^_),← pow_add]
  exact h i _ (by omega)

include hp in
lemma complete (ha : valid a t.1) : ∃ w, check t w = true := by
  obtain ⟨d,H,hd,h⟩ := simultaneous p.basis
    (fun ij : Fin 3 × Fin (3*p.dim) => weights a t ij.1 * a^ij.2.val)
  refine ⟨(d,H),(checked hp ha _).mpr ⟨hd,?_⟩⟩
  intro i j hj
  rw [mul_assoc]
  exact h (i,⟨j,hj⟩)

lemma form_eq (a : K) (b c : A) (x : Vec (Fin 3) K) :
    form (weights a (l,b,c)) x x =
      x 0 ^ 2 - val a b * x 1 ^ 2 - val a c * x 2 ^ 2 := by
  rw [weight_eq]
  simp [form,Fin.sum_univ_three]
  ring

lemma affine {b c x y z : K} (hb : b ≠ 0) (hn : ¬ (x = 0 ∧ y = 0 ∧ z = 0))
    (h : x^2 - b*y^2 - c*z^2 = 0) : ∃ u v : K, u^2 - b*v^2 = c := by
  by_cases hz : z = 0
  · subst z
    have hy : y ≠ 0 := by
      intro e
      apply hn
      exact ⟨by simpa [e] using h,e,rfl⟩
    let r := x/y
    have hr : r^2 = b := by
      unfold r
      rw [div_pow,div_eq_iff (pow_ne_zero 2 hy)]
      simpa using sub_eq_zero.mp (show x^2-b*y^2 = 0 by simpa using h)
    have nr : r ≠ 0 := by
      intro e
      exact hb (by rw [← hr,e]; simp)
    refine ⟨(c+1)/2,(c-1)/(2*r),?_⟩
    rw [← hr]
    field_simp
    ring
  refine ⟨x/z,y/z,?_⟩
  field_simp
  linear_combination h

lemma iso_iff {b c : A} (hb : val a b ≠ 0) :
    hasZero (weights a (l,b,c)) ↔ ∃ x y : K, x^2 - val a b * y^2 = val a c := by
  constructor
  · rintro ⟨x,hx,h⟩
    rw [form_eq] at h
    apply affine hb _ h
    rintro ⟨h₀,h₁,h₂⟩
    exact hx (by funext i; fin_cases i <;> assumption)
  rintro ⟨x,y,h⟩
  refine ⟨![x,y,1],?_,?_⟩
  · intro e
    exact one_ne_zero (congrFun e 2 : (1:K) = 0)
  · rw [form_eq]
    simpa using sub_eq_zero.mpr h

def zeroTriple (t : Task) (x y z : A) :=
  let term (b u : A) := mulA b (mulA u u)
  !(isZeroA t.1 x && (isZeroA t.1 y && isZeroA t.1 z)) &&
    isZeroA t.1 (addA (mulA x x) (addA (term (neg t.2.1) y) (term (neg t.2.2) z)))

lemma zeroTriple_iff (ha : valid a t.1) (x y z : A) :
    zeroTriple t x y z = true ↔
      let u : Vec (Fin 3) K := ![val a x,val a y,val a z]
      u ≠ 0 ∧ form (weights a t) u u = 0 := by
  rcases t with ⟨l,b,c⟩
  have hne : (![val a x,val a y,val a z] : Vec (Fin 3) K) = 0 ↔
      val a x = 0 ∧ val a y = 0 ∧ val a z = 0 := by
    constructor
    · exact fun e => ⟨congrFun e 0,congrFun e 1,congrFun e 2⟩
    rintro ⟨hx,hy,hz⟩
    funext i
    fin_cases i <;> assumption
  simp only [zeroTriple,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,isZeroA_iff a ha.1,
    ne_eq,hne,form_eq,val_addA,val_mulA,neg]
  simp [val_cons]
  ring_nf
  simp

def decideZero (t : Task) (w : Cert) :=
  let v := choices t.1 (ceiling 3 (width t.1) w.2)
  v.any fun x => v.any fun y => v.any fun z => zeroTriple t x y z

include hp in
lemma decision (ha : valid a t.1) {w : Cert} (hw : check t w = true) :
    decideZero t w = true ↔ hasZero (weights a t) := by
  simp only [decideZero,List.any_eq_true,zeroTriple_iff ha]
  constructor
  · rintro ⟨x,_,y,_,z,_,h⟩
    exact ⟨_,h⟩
  intro h
  have hd : (w.1:K) ≠ 0 := Nat.cast_ne_zero.mpr ((checked hp ha w).mp hw).1.ne'
  obtain ⟨x,hx,hq,h⟩ := small_zero hd (sound hp ha hw) h
  rw [Fintype.card_fin] at h
  have pick (i : Fin 3) : ∃ v ∈ choices t.1 (ceiling 3 (width t.1) w.2), val a v = x i := by
    rw [width,length_word ha.1 hp]
    exact code_exists ha.1 hp _ (h i)
  obtain ⟨r,hr,er⟩ := pick 0
  obtain ⟨s,hs,es⟩ := pick 1
  obtain ⟨u,hu,eu⟩ := pick 2
  have e : ![val a r,val a s,val a u] = x := by
    rw [er,es,eu]
    funext i
    fin_cases i <;> rfl
  exact ⟨r,hr,s,hs,u,hu,by rw [e]; exact ⟨hx,hq⟩⟩

section Algorithms
open Computable

lemma ceilingC : Computable₂ (ceiling 3) := by
  have h : Primrec (fun u : ℕ × ℕ => sample 3 u.1 u.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const (3*3)) (powP.comp Primrec.fst (Primrec.const 3)))
      Primrec.snd) (Primrec.const 4)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (powP.comp h (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst))) (Primrec.const 1)).to₂.to_comp

lemma widthC : Computable width :=
  Primrec.list_length.to_comp.comp (canonC.comp (Computable.id.pair (const [])))

lemma diskC : Computable disk :=
  mapC intsP.to_comp (intRatP.to_comp.comp snd).to₂

lemma choicesC : Computable₂ choices :=
  (wordsP.to_comp.comp (diskC.comp snd) (widthC.comp fst)).to₂

variable {V : Type} [Primcodable V]

lemma withinC {l v : V → A} {H : V → ℕ} (cl : Computable l) (ch : Computable H)
    (cv : Computable v) : Computable (fun t => within (l t) (H t) (v t)) := by
  have cc : Computable₂ (fun u : V => fun x : ℚ =>
      (disk (H u)).any (fun y => decide (x = y))) :=
    (anyC (diskC.comp (ch.comp fst)) (Primrec.eq.decide.to_comp.comp (snd.comp fst) snd).to₂).to₂
  exact allC (canonC.comp (cl.pair cv)) cc

lemma negC : Computable neg := mulAC.comp (const [-1]) Computable.id

lemma entriesC : Computable entries :=
  list_cons.comp (const [1]) (list_cons.comp (negC.comp (fst.comp snd))
    (list_cons.comp (negC.comp (snd.comp snd)) (const [])))

lemma numC : Computable (fun i : ℕ => [(i:ℚ)]) := by
  have c : Computable (fun i : ℕ => (i:ℚ)) :=
    (intRatP.to_comp.comp primrec_int_ofNat.to_comp).of_eq (by intro i; simp)
  exact list_cons.comp c (const [])

lemma tripleC {d i : V → ℕ} {v : V → A} (cd : Computable d) (cv : Computable v)
    (ci : Computable i) : Computable (fun t => triple (d t) (v t) (i t)) :=
  mulAC.comp (mulAC.comp (numC.comp cd) cv) (powAC.comp (const [0,1]) ci)

lemma checkC : Computable₂ check := by
  have cl : Computable (fun t : Task × Cert => t.1.1) := fst.comp fst
  have cd : Computable (fun t : Task × Cert => t.2.1) := fst.comp snd
  have ch : Computable (fun t : Task × Cert => t.2.2) := snd.comp snd
  have cr := Primrec.list_range.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (const 3) (widthC.comp cl))
  have row : Computable₂ (fun t : Task × Cert => fun v : A =>
      (List.range (3 * width t.1.1)).all fun i => within t.1.1 t.2.2 (triple t.2.1 v i)) := by
    refine Computable₂.mk ?_
    exact allC (cr.comp fst) (withinC (cl.comp (fst.comp fst)) (ch.comp (fst.comp fst))
      (tripleC (cd.comp (fst.comp fst)) (snd.comp fst) snd)).to₂
  exact (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (const 0) cd)
    (allC (entriesC.comp fst) row)).to₂

lemma tripleTestC {t : V → Task} {x y z : V → A}
    (ct : Computable t) (cx : Computable x) (cy : Computable y) (cz : Computable z) :
    Computable (fun i => zeroTriple (t i) (x i) (y i) (z i)) := by
  have cl := fst.comp ct
  have h := Primrec.and.to_comp.comp (isZeroAC.comp cl cx)
    (Primrec.and.to_comp.comp (isZeroAC.comp cl cy) (isZeroAC.comp cl cz))
  have u := mulAC.comp (negC.comp (fst.comp (snd.comp ct))) (mulAC.comp cy cy)
  have v := mulAC.comp (negC.comp (snd.comp (snd.comp ct))) (mulAC.comp cz cz)
  exact Primrec.and.to_comp.comp (Primrec.not.to_comp.comp h)
    (isZeroAC.comp cl (addAC.comp (mulAC.comp cx cx) (addAC.comp u v)))

lemma decideC : Computable₂ decideZero := by
  have h : Computable (fun t : Task × Cert => choices t.1.1 (ceiling 3 (width t.1.1) t.2.2)) :=
    choicesC.comp (fst.comp fst)
      (ceilingC.comp (widthC.comp (fst.comp fst)) (snd.comp snd))
  refine Computable₂.mk ?_
  exact anyC h (anyC (h.comp fst) (anyC (h.comp (fst.comp fst))
    (tripleTestC (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
      (snd.comp fst) snd).to₂).to₂).to₂
end Algorithms

theorem solve :
    ∃ f : Task →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K)
      (l : A), valid a l → ∀ b c, val a b ≠ 0 → ∃ r ∈ f (l,b,c),
        (r = true ↔ ∃ x y : K, x^2 - val a b * y^2 = val a c) := by
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search checkC
  refine ⟨_,cg.map decideC,?_⟩
  intro K _ _ a l ha b c hb
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral a) ha.2
  have hp : p.gen = a := rfl
  obtain ⟨w,hw,h⟩ := hg (l,b,c) (complete hp ha)
  exact ⟨_,Part.mem_map (decideZero (l,b,c)) hw,(decision hp ha h).trans (iso_iff hb)⟩

end ConicDrop

theorem Conjectures.CenterManuscripts.FieldConicNormDecision : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); (∃ f : A × A × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b c : A, val a b ≠ 0 → val a c ≠ 0 → ∃ r ∈ f (l,b,c), (r = true ↔ ∃ x y : K, x^2 - val a b * y^2 = val a c))) := by
  classical
  intro A P pol valid val
  obtain ⟨f,cf,hf⟩ := ConicDrop.solve
  exact ⟨f,cf,fun K _ _ a l ha b c hb _ => hf K a l ha b c hb⟩

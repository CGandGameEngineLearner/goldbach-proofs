import Conjectures.Goldbach.Ogp06LocalLaw.Grid.Frame

section
/-!
A correlation between the coefficients at pn and n. The two heights need
not be equal. This allows horizontal shifts before the modular substitution.
-/
noncomputable section
open Finset Filter OGP.Grid
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

def beat (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x : ℝ) (n : ℕ) :=
  amp k a U (p*n) * conj (amp k a V n) * tone n x

def packet (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x : ℝ) :=
  ∑' n, beat k a p U V x n

def diag (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (X x : ℝ) :=
  packet k a p (p*X) X x

def wave (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) := diag k a 1 X x

variable {N k p n : ℕ} {a : ℕ → ℂ} {U V x J X : ℝ}

lemma beat_norm (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x : ℝ) (n : ℕ) :
    ‖beat k a p U V x n‖ = ‖amp k a U (p*n)‖ * ‖amp k a V n‖ := by
  rw [beat,norm_mul,norm_mul,Complex.norm_conj,tone_norm,mul_one]

lemma wave_one (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) :
    wave k a X x = ∑' n, ((dataAt k a X).w n : ℂ) * tone n x := by
  simp only [wave,diag,packet,beat,Nat.cast_one,one_mul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,dataAt]

def Energy (k : ℕ) (a : ℕ → ℂ) (J : ℝ) : Prop :=
  ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ, ∑ n ∈ S, ‖amp k a X n‖^2 ≤ J

lemma Energy.block (h : Energy k a J) (hp : 0 < p) (hu : 0 < U) (hv : 0 < V)
    (S : Finset ℕ) :
    ∑ n ∈ S, ‖amp k a U (p*n)‖ * ‖amp k a V n‖ ≤ J := by
  have h₁ : ∑ n ∈ S, ‖amp k a U (p*n)‖^2 ≤ J := by
    have ht := h U hu (S.image fun n => p*n)
    rw [sum_image (show Set.InjOn (fun n : ℕ => p*n) ↑S from fun i _ j _ he =>
      Nat.eq_of_mul_eq_mul_left hp he)] at ht
    exact ht
  have h₂ := h V hv S
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [mul_sum,two_mul J]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  exact sum_le_sum fun n _ => by nlinarith only [sq_nonneg (‖amp k a U (p*n)‖-‖amp k a V n‖)]

lemma Energy.bounded (h : Energy k a J) (hp : 0 < p) (hu : 0 < U) (hv : 0 < V) (x : ℝ) :
    Summable (beat k a p U V x) ∧ ‖packet k a p U V x‖ ≤ J := by
  have h₁ (S : Finset ℕ) : ∑ n ∈ S, ‖beat k a p U V x n‖ ≤ J := by
    simp only [beat_norm]
    exact h.block hp hu hv _
  have hs : Summable fun n => ‖beat k a p U V x n‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) (fun _ => h₁ _)
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum
    (Eventually.of_forall h₁))⟩

lemma Energy.sums (h : Energy k a J) (hp : 0 < p) (hx : 0 < X) (x : ℝ) :
    HasSum (beat k a p (p*X) X x) (diag k a p X x) :=
  (h.bounded hp (by positivity : 0 < (p:ℝ)*X) hx x).1.hasSum

lemma Energy.wave (h : Energy k a J) (hx : 0 < X) (x : ℝ) :
    HasSum (fun n => ((dataAt k a X).w n : ℂ) * tone n x) (wave k a X x) := by
  have eq : beat k a 1 X X x = fun n => ((dataAt k a X).w n : ℂ) * tone n x := by
    funext n
    simp only [beat,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,dataAt]
  rw [← eq,OGP.Model.wave]
  simpa only [Nat.cast_one,one_mul] using h.sums (p := 1) one_pos hx x

lemma energy (f : Wave N k a) : ∃ J, 0 < J ∧ Energy k a J := squares f

lemma summable (f : Wave N k a) (hp : 0 < p) (hu : 0 < U) (hv : 0 < V) (x : ℝ) :
    Summable (beat k a p U V x) := by
  obtain ⟨_,_,h⟩ := energy f
  exact (h.bounded hp hu hv x).1

end OGP.Model
end
end

section
/-! Group an offset product by its signed frequencies. The bound on all
nonzero aliases is independent of the starting point on a prime grid. -/
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

def path (P Q : ℝ → ℂ) (p : ℕ) (x y t : ℝ) :=
  P (t+x) * conj (Q (p*t+y))

def sampled (P Q : ℝ → ℂ) (p : ℕ) (x y t : ℝ) (q m : ℕ) :=
  path P Q p x y (m/q+t)

def trunc (p : ℕ) (U V : ℝ) :=
  (Icc 1 (Grid.cut V)).filter fun n => p*n ≤ Grid.cut U

def finite (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x : ℝ) :=
  ∑ n ∈ trunc p U V, beat k a p U V x n

def character (j : ℤ) (x : ℝ) := Complex.exp (2 * π * Complex.I * j * x)

lemma char_norm (j : ℤ) (x : ℝ) : ‖character j x‖ = 1 := by
  simp [character,Complex.norm_exp]

lemma tone_sub (n : ℕ) (x y : ℝ) :
    tone n (x-y) = tone n x * conj (tone n y) := by
  rw [sub_eq_add_neg,tone_add]
  congr 1
  rw [tone,tone,← Complex.exp_conj]
  simp only [Complex.ofReal_neg,map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat,map_natCast]
  congr 1
  ring

lemma char_sub (i j : ℕ) (x : ℝ) :
    character ((i:ℤ)-j) x = tone i x * conj (tone j x) := by
  rw [character,tone,tone,← Complex.exp_conj,← Complex.exp_add]
  simp only [Int.cast_sub,Int.cast_natCast,map_mul,Complex.conj_I,
    Complex.conj_ofReal,map_ofNat,map_natCast]
  congr 1
  ring

lemma char_add (q m : ℕ) (j : ℤ) (t : ℝ) :
    character j (m/q+t) = character j t * phase q (j*m) := by
  rw [character,character,phase,← Complex.exp_add]
  push_cast
  congr 1
  ring

variable {p N k D : ℕ} {a : ℕ → ℂ} {U V x y : ℝ}

def along (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x y : ℝ) (t : ℝ) :=
  path (poly k a U) (poly k a V) p x y t

lemma finite_product (hp : 0 < p) (k : ℕ) (a : ℕ → ℂ) (U V x y : ℝ) :
    finite k a p U V (p*x-y) =
      ∑ i ∈ Icc 1 (Grid.cut U), ∑ j ∈ Icc 1 (Grid.cut V), if i = p*j then
        amp k a U i * tone i x * conj (amp k a V j * tone j y) else 0 := by
  rw [sum_comm,finite,trunc,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq']
  have hjp : 1 ≤ p*j := Nat.mul_pos hp (mem_Icc.mp hj).1
  simp only [mem_Icc,and_iff_right hjp,beat,tone_sub,tone_mul,map_mul]
  split <;> ring

theorem spectrum_along (hp : 0 < p) (k : ℕ) (a : ℕ → ℂ) (x y : ℝ)
    (hu : Grid.cut U ≤ D) (hv : p*Grid.cut V ≤ D) :
    ∃ c : ℤ → ℂ, c 0 = finite k a p U V (p*x-y) ∧
      ∀ t, along k a p U V x y t = ∑ j ∈ DeltaShift.spectrum D, c j * character j t := by
  let S := Icc 1 (Grid.cut U) ×ˢ Icc 1 (Grid.cut V)
  let l (v : ℕ × ℕ) := (v.1:ℤ) - ↑(p*v.2:ℕ)
  let w (v : ℕ × ℕ) := amp k a U v.1 * tone v.1 x * conj (amp k a V v.2 * tone v.2 y)
  have hm (v) (h : v ∈ S) : l v ∈ DeltaShift.spectrum D := by
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have h₁ := (mem_Icc.mp hi).2.trans hu
    have h₂ := (Nat.mul_le_mul_left p (mem_Icc.mp hj).2).trans hv
    rw [DeltaShift.spectrum,mem_Icc]
    unfold l
    omega
  refine ⟨fun j => ∑ v ∈ S.filter (fun v => l v = j), w v,?_,?_⟩
  · dsimp only [S]
    rw [sum_filter,sum_product,finite_product hp]
    simp only [l,w,sub_eq_zero,Int.ofNat_inj]
  intro t
  let F (v : ℕ × ℕ) := w v * character (l v) t
  rw [along,path,poly,poly,map_sum,sum_mul_sum]
  refine Eq.trans (b := ∑ v ∈ S, F v) ?_ ?_
  · dsimp only [S]
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [F,w,l,tone_add,tone_mul,char_sub,map_mul]
    ring
  rw [← sum_fiberwise_of_maps_to hm F]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun v hv => by rw [← (mem_filter.mp hv).2]

end OGP.Model
end
end

section
/-! Simultaneous approximation for every offset on one prime grid. -/
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {p N k D q L : ℕ} {a : ℕ → ℂ} {U V x y J S : ℝ}

lemma along_dft {c : ℤ → ℂ}
    (h : ∀ t, along k a p U V x y t = ∑ j ∈ DeltaShift.spectrum D, c j * character j t)
    (t : ℝ) (q : ℕ) :
    sampled (poly k a U) (poly k a V) p x y t q =
      evaluate D (fun j => c j * character j t) q := by
  funext m
  change along k a p U V x y (m/q+t) = _
  simp only [h,char_add,evaluate,mul_assoc]

lemma approx_alias {c : ℤ → ℂ}
    (h : ∀ t, along k a p U V x y t = ∑ j ∈ DeltaShift.spectrum D, c j * character j t)
    (t : ℝ) (hq : 0 < q) :
    ‖average q (sampled (poly k a U) (poly k a V) p x y t q) - c 0‖ ≤
      ∑ j ∈ aliases D q, ‖c j‖ := by
  rw [along_dft h,quadrature _ _ hq]
  have hz : (0:ℤ) ∈ (DeltaShift.spectrum D).filter (fun j => (q:ℤ) ∣ j) :=
    mem_filter.mpr ⟨mem_Icc.mpr (by omega),dvd_zero _⟩
  rw [← add_sum_erase _ _ hz,show character 0 t = 1 by simp [character],
      mul_one,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,char_norm,mul_one,aliases,le_refl]

lemma exact_grid (hp : 0 < p) (k : ℕ) (a : ℕ → ℂ) (x y t : ℝ)
    (hu : Grid.cut U < q) (hv : p*Grid.cut V < q) :
    average q (sampled (poly k a U) (poly k a V) p x y t q) =
      finite k a p U V (p*x-y) := by
  obtain ⟨c,hc,h⟩ := spectrum_along hp k a x y
    (le_max_left (Grid.cut U) (p*Grid.cut V)) (le_max_right _ _)
  rw [along_dft h,exact_mode (max_lt hu hv),hc]
  simp [character]

theorem choose_grid {P : Finset ℕ} (hp : 0 < p) (hU : Bounds k a J U)
    (hV : Bounds k a J V) (x y : ℝ)
    (hu : Grid.cut U ≤ D) (hv : p*Grid.cut V ≤ D)
    (hD : D ≤ L^2) (hs : 0 ≤ S) (hS : 2 * (D:ℝ) + 1 ≤ S^2)
    (hq : ∀ r ∈ P, Nat.Prime r ∧ L < r) {R : ℝ}
    (hr : 0 < R) (hs' : 0 < S) (hsize : S*R ≤ P.card) :
    ∃ q ∈ P, ∀ t : ℝ, ‖average q (sampled (poly k a U) (poly k a V) p x y t q) -
      finite k a p U V (p*x-y)‖ ≤ J^2/R := by
  obtain ⟨c,hc,h⟩ := spectrum_along hp k a x y hu hv
  have bd (r m : ℕ) (_ : 0 < r) : ‖evaluate D c r m‖ ≤ J^2 := by
    have ht := along_dft h 0 r
    simp only [show ∀ j, character j 0 = 1 by simp [character],mul_one] at ht
    rw [← ht]
    exact product_bd (hU.truncated _) (hV.truncated _)
  have hsum := (alias_total hD hq c).trans (coeff_norm (sq_nonneg J) bd hs hS)
  have ht : ∑ q ∈ P, ∑ j ∈ aliases D q, ‖c j‖ ≤ ∑ _q ∈ P, J^2/R := by
    rw [sum_const,nsmul_eq_mul]
    exact hsum.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right hsize
      (by positivity : 0 ≤ J^2/R)))
  have hn : P.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((mul_pos hs' hr).trans_le hsize))
  obtain ⟨q,hq',he⟩ := exists_le_of_sum_le hn ht
  exact ⟨q,hq',fun t => by rw [← hc]; exact (approx_alias h t (hq q hq').1.pos).trans he⟩

end OGP.Model
end
end

section
/-! Pass uniformly between infinite correlation sums and finite grids. -/
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

structure Envelope (k : ℕ) (a : ℕ → ℂ) (J R : ℝ) : Prop where
  one : 1 ≤ J
  pos : 0 < R
  zero : a 0 = 0
  freq : ∀ X, R ≤ X → Bounds k a J X
  uniform : ∀ X, 0 < X → ∀ n, ‖amp k a X n‖ ≤ J
  tail : ∀ X, R ≤ X → ∀ n, Grid.cut X < n → ‖amp k a X n‖ ≤ (1/X) * (1/(n:ℝ)^2)
  energy : Energy k a J
  zeta : (∑' n : ℕ, 1/(n:ℝ)^2) ≤ J

variable {N k p n : ℕ} {a : ℕ → ℂ} {U V x J R W : ℝ}

lemma envelope (f : Wave N k a) : ∃ J, 1 ≤ J ∧ ∀ᶠ R : ℝ in atTop, Envelope k a J R := by
  obtain ⟨A,ha,hA⟩ := bounds f
  obtain ⟨B,hb,hB⟩ := amp_uniform f
  obtain ⟨C,hc,hC⟩ := energy f
  let Z := ∑' n : ℕ, 1/(n:ℝ)^2
  let J := max A (max B (max C Z))
  have h₁ : A ≤ J := le_max_left _ _
  have h₂ : B ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : C ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : Z ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨J,ha.trans h₁,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hA.and (tail_point f))
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop 0] with R hr hr'
  refine ⟨ha.trans h₁,hr',f.zero,?_,fun X hx n => (hB X hx n).trans h₂,
    fun X hx => (hT X (hr.trans hx)).2,fun X hx S => (hC X hx S).trans h₃,h₄⟩
  intro X hx
  have t := (hT X (hr.trans hx)).1
  exact ⟨ha.trans h₁,fun x => (t.raw x).trans h₁,fun x => (t.truncated x).trans h₁,
    fun x => (t.error x).trans (div_le_div_of_nonneg_right h₁ (hr'.trans_le hx).le),
    t.total.trans h₁⟩

lemma Envelope.outside (h : Envelope k a J R) (hp : 0 < p) (hu : R ≤ U) (hv : R ≤ V)
    (x : ℝ) (hn : n ∉ trunc p U V) :
    ‖beat k a p U V x n‖ ≤ J/R * (1/(n:ℝ)^2) := by
  rw [beat_norm]
  rcases eq_or_ne n 0 with rfl|hn'
  · simp [amp,h.zero]
  have hj := zero_le_one.trans h.one
  have hu0 := h.pos.trans_le hu
  have hr := h.pos
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn'
  by_cases hh : n ≤ Grid.cut V
  · have hm : Grid.cut U < p*n :=
      lt_of_not_ge fun he => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0,hh⟩,he⟩)
    have he : (n:ℝ) ≤ ↑(p*n:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left n hp
    have hb := mul_le_mul (h.tail U hu _ hm) (h.uniform V (h.pos.trans_le hv) n)
      (norm_nonneg _) (by positivity)
    refine hb.trans ?_
    calc
      _ ≤ 1/R * (1/(n:ℝ)^2) * J := by gcongr
      _ = _ := by ring
  have hb := mul_le_mul (h.uniform U (h.pos.trans_le hu) (p*n)) (h.tail V hv n (lt_of_not_ge hh))
    (norm_nonneg _) hj
  exact hb.trans (le_trans (b := J * (1/R * (1/(n:ℝ)^2))) (by gcongr) (le_of_eq (by ring)))

lemma Envelope.truncate (h : Envelope k a J R) (hp : 0 < p) (hu : R ≤ U) (hv : R ≤ V)
    (x : ℝ) : ‖finite k a p U V x - packet k a p U V x‖ ≤ J^2/R := by
  have hs := (h.energy.bounded hp (h.pos.trans_le hu) (h.pos.trans_le hv) x).1
  have ht : Tendsto (fun S : Finset ℕ => ∑ n ∈ S, beat k a p U V x n)
      atTop (𝓝 (packet k a p U V x)) := hs.hasSum
  rw [norm_sub_rev]
  apply le_of_tendsto (ht.sub_const (finite k a p U V x)).norm
  filter_upwards [eventually_ge_atTop (trunc p U V)] with S hS
  change ‖∑ n ∈ S, beat k a p U V x n - finite k a p U V x‖ ≤ _
  rw [finite,← sum_sdiff_eq_sub hS]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n hn =>
    h.outside hp hu hv x (mem_sdiff.mp hn).2).trans ?_)
  rw [← mul_sum]
  have hr := h.pos
  have hj := zero_le_one.trans h.one
  have hm := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    (S \ trunc p U V) (fun n _ => by positivity)).trans h.zeta
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ J/R)).trans_eq (by ring)

end OGP.Model
end
end

section
/-! The energy of the product on the original and transformed grids. -/
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {p N k q D : ℕ} {a : ℕ → ℂ} {J R U V x y t : ℝ}

def actual (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x y t : ℝ) :=
  sampled (lineVal k a U) (lineVal k a V) p x y t

def approx (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x y t : ℝ) :=
  sampled (poly k a U) (poly k a V) p x y t

lemma Envelope.admissible (h : Envelope k a J R) (hu : R ≤ U) (hv : R ≤ V)
    (p : ℕ) (x y t : ℝ) (q m : ℕ) :
    ‖approx k a p U V x y t q m‖ ≤ J^2 ∧
    ‖approx k a p U V x y t q m - actual k a p U V x y t q m‖ ≤ 2*J^2/R := by
  have h₁ := h.freq U hu
  have h₂ := h.freq V hv
  unfold approx actual sampled path
  exact ⟨product_bd (h₁.truncated _) (h₂.truncated _),
    prod_approx h.pos (h₁.truncated _) (h₂.raw _) (h₁.restrict h.pos hu _)
      (h₂.restrict h.pos hv _)⟩

lemma avg_conj (q : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    average q (fun m => z * conj (f m)) = z * conj (average q f) := by
  rw [average,average,map_div₀,map_sum,map_natCast,← mul_sum,mul_div_assoc]

def Adjacent (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (U V x y t : ℝ) (q : ℕ) (E : ℝ) :=
  ‖average q (approx k a p U V x y t q) - finite k a p U V (p*x-y)‖ ≤ E

theorem Envelope.compare (h : Envelope k a J R) (hp : 0 < p)
    (hu : R ≤ U) (hv : R ≤ V) (hq : R ≤ q)
    (ha : Adjacent k a p U V x y t q (J^2/R))
    {U' V' x' y' t' : ℝ} (hu' : R ≤ U') (hv' : R ≤ V')
    (huq : Grid.cut U' < q) (hvq : p*Grid.cut V' < q)
    {z : ℂ} (hz : ‖z‖ = 1) (e : Equiv.Perm (ZMod q))
    (he : ∀ m ∈ range q, m ≠ 0 →
      actual k a p U V x y t q m = z * conj (actual k a p U' V' x' y' t' q (e m).val)) :
    ‖packet k a p U V (p*x-y) - z * conj (packet k a p U' V' (p*x'-y'))‖ ≤ 9*J^2/R := by
  let F := approx k a p U V x y t q
  let G := approx k a p U' V' x' y' t' q
  have hr := h.pos
  have : NeZero q := ⟨(Nat.cast_pos (α := ℝ) |>.mp (hr.trans_le hq)).ne'⟩
  have hb : ‖average q F - average q (fun j => z * conj (G j))‖ ≤ 2*J^2/q+4*J^2/R := by
    refine avg_compare (E := 4*J^2/R) (B := J^2) e F _ (by positivity)
      (h.admissible hu hv p x y t q 0).1 (fun j => ?_) ?_
    · rw [norm_mul,hz,one_mul,Complex.norm_conj]
      exact (h.admissible hu' hv' p x' y' t' q j).1
    intro m hm h0
    refine (norm_sub_le_norm_sub_add_norm_sub _ (actual k a p U V x y t q m) _).trans ?_
    rw [show 4*J^2/R = 2*J^2/R+2*J^2/R by ring]
    refine add_le_add (h.admissible hu hv p x y t q m).2 ?_
    rw [he m hm h0,← mul_sub,← map_sub,norm_mul,hz,one_mul,Complex.norm_conj,norm_sub_rev]
    exact (h.admissible hu' hv' p x' y' t' q _).2
  have hfg : ‖average q F - z * conj (finite k a p U' V' (p*x'-y'))‖ ≤ 6*J^2/R := by
    rw [avg_conj] at hb
    unfold G approx at hb
    rw [exact_grid hp k a x' y' t' huq hvq] at hb
    exact hb.trans ((add_le_add (div_le_div_of_nonneg_left (by positivity) hr hq)
      le_rfl).trans_eq (by ring))
  have h₁ := h.truncate hp hu hv (p*x-y)
  have h₂ := h.truncate hp hu' hv' (p*x'-y')
  have h₃ : ‖packet k a p U V (p*x-y) - average q F‖ ≤ J^2/R + J^2/R := by
    rw [norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha h₁)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (average q F) _).trans ?_
  refine (add_le_add h₃ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hfg ?_))).trans_eq (show J^2/R+J^2/R+(6*J^2/R+J^2/R) = 9*J^2/R by ring)
  rw [← mul_sub,← map_sub,norm_mul,hz,one_mul,Complex.norm_conj]
  exact h₂

end OGP.Model
end
end

section
/-! Modular transformation on a line with a horizontal offset l/X. -/
noncomputable section
open Finset Filter OGP.Grid
open scoped Real ComplexConjugate Classical
namespace OGP.Model

def stretch (l : ℝ) := 1+l^2

def turn (l : ℝ) : ℂ := (-l+Complex.I)/(↑(√(stretch l)):ℂ)

lemma stretch_pos (l : ℝ) : 0 < stretch l := by unfold stretch; positivity

lemma turn_norm (l : ℝ) : ‖turn l‖ = 1 := by
  have h := stretch_pos l
  rw [turn,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_def,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.I_re,add_zero,Complex.add_im,
    Complex.neg_im,Complex.ofReal_im,neg_zero,Complex.I_im,zero_add,one_mul,neg_mul_neg]
  rw [show l*l+1=stretch l by unfold stretch;ring,div_self (Real.sqrt_pos.mpr h).ne']

variable {N k Q c u : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {X : ℝ}

lemma zden (hq : 0 < Q) (hx : 0 < X) (l : ℝ) (c : ℕ) :
    let Y := stretch l * scale Q X
    (Q:ℂ) * atHeight Y ((c:ℝ)/Q-l/Y) + (-(c:ℂ)) =
      ((-l+Complex.I) : ℂ) * X / (Q * (↑(stretch l):ℂ)) := by
  intro Y
  have hm : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hh := Complex.ofReal_ne_zero.mpr (stretch_pos l).ne'
  unfold Y atHeight scale
  push_cast
  field_simp
  ring

set_option maxHeartbeats 500000 in
lemma zaction (hq : 0 < Q) (hx : 0 < X) (l : ℝ) {v : ℤ}
    (hd : (u:ℤ)*(-c)-v*Q = 1) :
    let Y := stretch l * scale Q X
    let z := atHeight Y ((c:ℝ)/Q-l/Y)
    ((u:ℂ)*z+v) / ((Q:ℂ)*z+(-(c:ℂ))) = atHeight X ((u:ℝ)/Q+l/X) := by
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn' := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : (u:ℂ)*(-c)-(v:ℂ)*Q = 1 := by exact_mod_cast hd
  have hh := Complex.ofReal_ne_zero.mpr (stretch_pos l).ne'
  have hu : (-(l:ℂ)+Complex.I) ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this
  dsimp only
  rw [zden hq hx,atHeight,atHeight,scale]
  push_cast
  field_simp
  simp only [stretch,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow] at *
  linear_combination -(Q:ℂ)*(1+(l:ℂ)^2)*he - (Q:ℂ)*Complex.I_sq

lemma zden_factor (hq : 0 < Q) (_hx : 0 < X) (l : ℝ) :
    ((-l+Complex.I) : ℂ) * X / (Q * (↑(stretch l):ℂ)) =
      turn l * (↑(X/Q/√(stretch l)):ℂ) := by
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht := stretch_pos l
  have he : (↑(√(stretch l)):ℂ)^2 = (↑(stretch l):ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt ht.le]
  have hh := Complex.ofReal_ne_zero.mpr ht.ne'
  have hc := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [turn]
  push_cast
  field_simp
  rw [he]

lemma zscale (hq : 0 < Q) (hx : 0 < X) (l : ℝ) (k : ℕ) :
    (X/Q/√(stretch l))^k * (stretch l * scale Q X)^((k:ℝ)/2) = X^((k:ℝ)/2) := by
  have ht := stretch_pos l
  have he : √(stretch l)^k = stretch l ^ ((k:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht.le]
    congr 1
    ring
  rw [div_pow,he,Real.mul_rpow ht.le (scale_pos hq hx).le,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity),scale_factor hq hx]

lemma angled (f : Form N k χ a) (hq : 0 < Q) (hx : 0 < X) (hN : N ∣ Q)
    (huc : (c:ℤ)*u ≡ -1 [ZMOD (Q:ℤ)]) (l : ℝ) :
    let Y := stretch l * scale Q X
    ‖χ (-(c:ZMod N))‖ = 1 ∧
    lineVal k a X ((u:ℝ)/Q+l/X) = χ (-(c:ZMod N)) * turn l^k *
      lineVal k a Y ((c:ℝ)/Q-l/Y) := by
  intro Y
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp huc
  have hd : (u:ℤ)*(-c)-v*Q = 1 := by linear_combination hv
  have hw := Int.natCast_dvd_natCast.mpr hN
  constructor
  · simpa only [Int.cast_neg,Int.cast_natCast] using char_unit χ hd hw
  have hy : 0 < Y := mul_pos (stretch_pos l) (scale_pos hq hx)
  have h := f.modular _ _ _ _ hd hw _ (height_pos hy ((c:ℝ)/Q-l/Y))
  push_cast at h
  unfold Y at h
  rw [zaction hq hx l hd,zden hq hx,zden_factor hq hx,mul_pow] at h
  have h₁ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx ((k:ℝ)/2)).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy ((k:ℝ)/2)).ne'
  have he : (↑(X/Q/√(stretch l)) : ℂ)^k * (↑(Y^((k:ℝ)/2)) : ℂ) = (↑(X^((k:ℝ)/2)) : ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,zscale hq hx]
  rw [lineVal,lineVal,h,← mul_div_assoc,div_eq_div_iff h₁ h₂]
  dsimp only [Y] at he
  linear_combination χ (-(c:ZMod N)) * turn l^k *
    series a (atHeight (stretch l * scale Q X) ((c:ℝ)/Q-l/(stretch l * scale Q X))) * he

end OGP.Model
end
end

section
/-!
Two inverse residues on the same denominator. The second horizontal
coordinate equals p times the first, less b/d. Inversion interchanges
the roles of the coordinates and replaces b by c.
-/
noncomputable section
open Finset OGP.Grid MaassReduction.Harcos
open scoped Classical
namespace OGP.Model

variable {N L q d p b c u v t j m A S : ℕ}

structure Match (p q d L b c u v : ℕ) : Prop where
  pos : 0 < d
  fee : 0 < L
  orig : p*u = v+L*b
  unit : v.Coprime (d*L)
  agree : c * (u*q) * (v*q) ≡ b [MOD d]

lemma Match.cond (h : Match p q d L b c u v) (hq : q.Coprime (d*L))
    (hm : matchD (q*(d*L)) t (p*m*(d*L)+v*q)) :
    matchD (q*(d*L)) (p*t+q*L*c) (m*(d*L)+u*q) := by
  have ha : v.Coprime d := h.unit.of_dvd_right (dvd_mul_right _ _)
  have hb : q.Coprime d := hq.of_dvd_right (dvd_mul_right _ _)
  have ht : (t:ℤ)*(v*q) ≡ -1 [ZMOD (d:ℤ)] := by
    have hx := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr
      (dvd_mul_of_dvd_right (dvd_mul_right d L) q)) hm
    rw [Int.modEq_iff_dvd] at hx ⊢
    obtain ⟨z,hz⟩ := hx
    refine ⟨z+t*p*m*L,?_⟩
    push_cast at hz
    linear_combination hz
  have hc : (c:ℤ)*(u*q)*(v*q) ≡ b [ZMOD (d:ℤ)] := by exact_mod_cast h.agree
  have hv : IsCoprime ((v:ℤ)*q) d := by
    rw [← Nat.cast_mul]
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using ha.mul_left hb)
  have hx : (d:ℤ) ∣ (t:ℤ)*b+c*(u*q) := by
    apply hv.symm.dvd_of_dvd_mul_right
    rw [Int.modEq_iff_dvd] at hc ht
    obtain ⟨z,hz⟩ := hc
    obtain ⟨w,hw⟩ := ht
    refine ⟨-z-w*b,?_⟩
    linear_combination -hz - (b:ℤ)*hw
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp hm
  have hh : (p:ℤ)*u=v+L*b := by exact_mod_cast h.orig
  refine Int.modEq_iff_dvd.mpr ⟨w-z-L*c*m,?_⟩
  push_cast at hw ⊢
  linear_combination hw - (t:ℤ)*q*hh - (q:ℤ)*L*hz

lemma Match.inverse (h : Match p q d L b c u v) (hpq : q.Coprime p)
    (hq : q.Coprime (d*L)) (hpr : q.Prime) :
    ∃ (e : Equiv.Perm (ZMod q)) (A : ℕ), ∀ m ∈ range q, m ≠ 0 →
      let t := d*L*(e m).val+q*A
      matchD (q*(d*L)) (p*t+q*L*c) (m*(d*L)+u*q) ∧
      matchD (q*(d*L)) t (p*m*(d*L)+v*q) := by
  have : Fact q.Prime := ⟨hpr⟩
  obtain ⟨e,he⟩ := Crt.permutation hpq hq
  obtain ⟨A,hA⟩ := Crt.choose_shift (N := 1) (Nat.mul_pos h.pos h.fee)
    (Nat.coprime_one_right _) hq h.unit
  refine ⟨e,A,fun m hm hm0 => ?_⟩
  have hm' : (m:ZMod q) ≠ 0 := fun hh => hm0 (by
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hm),ZMod.val_zero] using congrArg ZMod.val hh)
  have hj : ((1:ℕ):ZMod q)* ↑(d*L:ℕ)^2 * ↑(p*m:ℕ) * ↑(e m).val = -1 := by
    rw [ZMod.natCast_val,ZMod.cast_id,Nat.cast_one,one_mul,Nat.cast_mul p]
    exact (by ring : (↑(d*L:ℕ) : ZMod q)^2 * (p*m) * e m = p* ↑(d*L:ℕ)^2*m*e m).trans
      (he _ hm')
  have hi := (Crt.congruences hq hA hj).1
  simp only [Nat.cast_one,one_mul] at hi
  have hm' : matchD (q*(d*L)) (d*L*(e m).val+q*A) (p*m*(d*L)+v*q) := by
    unfold matchD
    push_cast at hi ⊢
    exact hi
  exact ⟨h.cond hq hm',hm'⟩

lemma Match.numerators (h : Match p q d L b c u v) (hq : 0 < q) (m : ℕ) :
    ((m*(d*L)+u*q:ℕ):ℝ)/(↑(q*(d*L)):ℝ) = (m:ℝ)/q + u/↑(d*L:ℕ) ∧
    ((p*m*(d*L)+v*q:ℕ):ℝ)/(↑(q*(d*L)):ℝ) =
      p*((m:ℝ)/q + u/↑(d*L:ℕ)) - (b:ℝ)/d := by
  have hd := h.pos
  have hl := h.fee
  have ho : (p:ℝ)*u=v+L*b := by exact_mod_cast h.orig
  push_cast
  constructor
  · field_simp
  field_simp
  linear_combination -(q:ℝ)*ho

lemma Match.denominators (h : Match p q d L b c u v) (hq : 0 < q) (j A : ℕ) :
    let t := d*L*j+q*A
    ((p*t+q*L*c:ℕ):ℝ)/(↑(q*(d*L)):ℝ) = p*((j:ℝ)/q + A/↑(d*L:ℕ)) + (c:ℝ)/d ∧
    (t:ℝ)/(↑(q*(d*L)):ℝ) = (j:ℝ)/q + A/↑(d*L:ℕ) := by
  have hd := h.pos
  have hl := h.fee
  dsimp
  push_cast
  constructor <;> field_simp

end OGP.Model
end
end

section
/-!
Offsets l and 1/l have the same transformed horizontal displacement.
The two new exponential damping rates sum to one, independently of l.
-/
noncomputable section
open Finset Filter OGP.Grid
open scoped Real ComplexConjugate Classical
namespace OGP.Model

def ratio (l : ℝ) := 4/(stretch l * stretch (1/l))
def damping (k : ℕ) (l : ℝ) := ratio l ^ ((k:ℝ)/2)
def rot (k : ℕ) (l : ℝ) := turn l^k * conj (turn (1/l)^k)
def response (k : ℕ) (l : ℝ) := rot k l * (damping k l:ℂ)

variable {k p n : ℕ} {a : ℕ → ℂ} {l X : ℝ}

lemma rot_norm (k : ℕ) (l : ℝ) : ‖rot k l‖ = 1 := by
  rw [rot,norm_mul,Complex.norm_conj,norm_pow,norm_pow,turn_norm,turn_norm,one_pow,one_mul]

lemma ratio_le (hl : 0 < l) : ratio l ≤ 1 := by
  have h := stretch_pos l
  have h' := stretch_pos (1/l)
  rw [ratio,div_le_one (by positivity),stretch,stretch]
  have he : l*(1/l)=1 := by field_simp
  nlinarith only [sq_nonneg (l-1/l),he,congrArg (fun x : ℝ => x^2) he]

lemma response_bd (k : ℕ) (hl : 0 < l) : ‖response k l‖ ≤ 1 := by
  have hm : 0 ≤ ratio l := by unfold ratio stretch; positivity
  rw [response,norm_mul,rot_norm,one_mul,Complex.norm_real,damping,Real.norm_of_nonneg
    (Real.rpow_nonneg hm _)]
  exact Real.rpow_le_one hm (ratio_le hl) (by positivity)

lemma response_one (k : ℕ) : response k 1 = 1 := by
  have h : ratio 1 = 1 := by norm_num [ratio,stretch]
  simp only [response,rot,damping,h,Real.one_rpow,Complex.ofReal_one,mul_one,div_one,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,turn_norm,one_pow]

lemma slant_zero (hl : 0 < l) :
    (1/l)/stretch (1/l) = l/stretch l ∧
    1/stretch (1/l) + 1/stretch l = 1 := by
  have h : 0 < 1+l^2 := by positivity
  have h' : 0 < 1+(1/l)^2 := by positivity
  unfold stretch
  constructor <;> field_simp <;> ring

lemma beat_eq (k : ℕ) (a : ℕ → ℂ) (p n : ℕ) (U V x : ℝ) :
    beat k a p U V x n = (a (p*n) * conj (a n) * tone n x) *
      (↑(Real.exp (-(2*π*(p*n:ℝ)/U+2*π*n/V)) /
        (U^((k:ℝ)/2) * V^((k:ℝ)/2))):ℂ) := by
  rw [beat,amp,amp,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.ofReal_div,Complex.ofReal_mul,neg_add,Real.exp_add,Complex.ofReal_mul,Nat.cast_mul]
  ring

lemma slant_height (hl : 0 < l) (hp : 0 < p) (hx : 0 < X) (n : ℕ) :
    2*π*(p*n:ℝ)/(stretch (1/l)*(p*X))+2*π*n/(stretch l*X) =
      2*π*(p*n:ℝ)/(p*(2*X))+2*π*n/(2*X) := by
  have h := stretch_pos l
  have h' := stretch_pos (1/l)
  calc
    _ = 2*π*n/X * (1/stretch (1/l) + 1/stretch l) := by field_simp
    _ = _ := by rw [(slant_zero hl).2];field_simp;ring

lemma slant_scale (hp : 0 < p) (hx : 0 < X) (l : ℝ) (k : ℕ) :
    damping k l * ((stretch (1/l)*(p*X))^((k:ℝ)/2) * (stretch l*X)^((k:ℝ)/2)) =
      (p*(2*X))^((k:ℝ)/2) * (2*X)^((k:ℝ)/2) := by
  have h := stretch_pos l
  have h' := stretch_pos (1/l)
  have ht : 0 < ratio l := by unfold ratio;positivity
  rw [damping,← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow ht.le
    (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  unfold ratio
  field_simp
  ring

lemma slant_packet (hl : 0 < l) (hp : 0 < p) (hx : 0 < X)
    (k : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    packet k a p (stretch (1/l)*(p*X)) (stretch l*X) x =
      (damping k l : ℂ) * diag k a p (2*X) x := by
  rw [diag,packet,packet,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [beat_eq,beat_eq,slant_height hl hp hx,← slant_scale hp hx l k]
  have hd : (damping k l:ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by unfold damping ratio stretch;positivity)
  have aux (A B C : ℂ) : A*(B/C) = (damping k l : ℂ)*(A*(B/(damping k l*C))) := by
    rw [mul_comm (damping k l:ℂ) C,div_mul_eq_div_div,← mul_div_assoc A (B/C),mul_div_cancel₀ _ hd]
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_mul (damping k l)]
  exact aux _ _ _

end OGP.Model
end
end

section
/-! The Hecke dilation p moves from one translate to the other. -/
noncomputable section
open Finset Filter OGP.Grid
open scoped Real ComplexConjugate Classical
namespace OGP.Model

variable {N k p q L d b c u v : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {X Y l : ℝ}

lemma turn_cancel {w : ℂ} (hw : ‖w‖ = 1) (k : ℕ) (l : ℝ) (g a b : ℂ) :
    g * w * turn l ^ k * a * conj (w * turn (1/l) ^ k * b) =
      g * rot k l * conj (b * conj a) := by
  have he : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  rw [rot,map_mul,map_mul,map_mul,starRingEnd_self_apply]
  linear_combination g * turn l^k * conj (turn (1/l)^k) * a * conj b * he

lemma flip_x (hp : 0 < p) (_hx : 0 < X) (l : ℝ) (b d : ℕ) :
    (p:ℝ)*(l/(p*X)) - ((1/l)/X-b/d) = b/d+(l-1/l)/X := by
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0)]
  ring

lemma flip_y (hp : 0 < p) (_hy : 0 < Y) (hl : 0 < l) (c d : ℕ) :
    (p:ℝ)*(-((1/l)/(stretch (1/l)*(p*Y)))) - (c/d-l/(stretch l*Y)) = -(c/d:ℝ) := by
  rw [mul_neg,mul_left_comm (stretch (1/l)),← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0),div_mul_eq_div_div (1/l) (stretch (1/l))]
  rw [(slant_zero hl).1]
  ring

lemma inverted (f : Form N k χ a) (hp : 0 < p) (hx : 0 < X)
    (hq : 0 < q) (hN : N ∣ L) (l : ℝ) (h : Match p q d L b c u v)
    {m j A : ℕ} (h₁ : matchD (q*(d*L)) (p*(d*L*j+q*A)+q*L*c) (m*(d*L)+u*q))
    (h₂ : matchD (q*(d*L)) (d*L*j+q*A) (p*m*(d*L)+v*q)) :
    let Y := scale (q*(d*L)) (p*X)
    actual k a p (p*X) X (l/(p*X)) ((1/l)/X-b/d) ((u:ℝ)/↑(d*L:ℕ)) q m =
      χ p * rot k l * conj (actual k a p (stretch (1/l)*(p*Y)) (stretch l*Y)
        (-((1/l)/(stretch (1/l)*(p*Y)))) (c/d-l/(stretch l*Y)) ((A:ℝ)/↑(d*L:ℕ)) q j) := by
  intro Y
  have hz : 0 < q*(d*L) := Nat.mul_pos hq (Nat.mul_pos h.pos h.fee)
  have hw := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hN d) q
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hX := (angled f hz (mul_pos hp' hx) hw h₁ l).2
  obtain ⟨hω,hY⟩ := angled f hz hx hw h₂ (1/l)
  have hs : scale (q*(d*L)) X = p*Y := by
    unfold Y scale
    field_simp
  obtain ⟨h₃,h₄⟩ := h.numerators hq m
  obtain ⟨h₅,h₆⟩ := h.denominators hq j A
  have h0 : (L:ZMod N) = 0 := (CharP.cast_eq_zero_iff _ _ _).mpr hN
  have hc : χ (-((↑(p*(d*L*j+q*A)+q*L*c:ℕ)):ZMod N)) =
      χ p * χ (-(↑(d*L*j+q*A:ℕ):ZMod N)) := by
    rw [← map_mul,mul_neg]
    simp only [Nat.cast_add,Nat.cast_mul,h0,mul_zero,zero_mul,add_zero]
  rw [h₃,h₅,hc] at hX
  rw [h₄,h₆,hs] at hY
  rw [sub_add_eq_add_sub,add_sub_assoc] at hY
  rw [add_sub_assoc] at hX
  unfold actual sampled path
  rw [hX,hY,← sub_eq_add_neg]
  exact turn_cancel hω k l _ _ _

end OGP.Model
end
end

section
/-! Compare the coefficients on the two sides of a matched pair of grids. -/
noncomputable section
open Finset Filter OGP.Grid
open scoped Real ComplexConjugate Classical
namespace OGP.Model

variable {N k p q L d b c u v : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {X Y l J R : ℝ}

def pulled (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (X x : ℝ) :=
  conj (diag k a p X (-x))

lemma pull_one (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) :
    pulled k a 1 X x = wave k a X x := by
  change conj (wave k a X (-x)) = _
  rw [wave_one,wave_one,Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  have ht : tone n (-x) = conj (tone n x) := by
    simpa [show tone n 0 = 1 by simp [tone]] using tone_sub n 0 x
  rw [map_mul,Complex.conj_ofReal,ht,starRingEnd_self_apply]

lemma match_move (f : Form N k χ a) (hp : 0 < p) (hc : p.Coprime N)
    (hl : 0 < l) (h : Envelope k a J R) (hx : R ≤ X) (hq : q.Prime)
    (hqp : q.Coprime p) (hqd : q.Coprime (d*L)) (hrq : R ≤ q) (hN : N ∣ L)
    (hM : Match p q d L b c u v) (he : Y = scale (q*(d*L)) (p*X))
    (ha : ∀ t : ℝ, Adjacent k a p (p*X) X (l/(p*X)) ((1/l)/X-b/d) t q (J^2/R))
    (hy : R ≤ Y) (h₁ : Grid.cut (stretch (1/l)*(p*Y)) < q)
    (h₂ : p*Grid.cut (stretch l*Y) < q) :
    ‖diag k a p X ((b:ℝ)/d+(l-1/l)/X) - χ p * response k l *
       pulled k a p (2*Y) ((c:ℝ)/d)‖ ≤ 9*J^2/R := by
  have hx0 := h.pos.trans_le hx
  have hy0 := h.pos.trans_le hy
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hu := hx.trans (le_mul_of_one_le_left hx0.le hp1)
  have hw := hy.trans (le_mul_of_one_le_left hy0.le hp1)
  have hu' := hw.trans (le_mul_of_one_le_left (h.pos.trans_le hw).le
    (show 1 ≤ stretch (1/l) by unfold stretch; exact le_add_of_nonneg_right (sq_nonneg _)))
  have hv' := hy.trans (le_mul_of_one_le_left hy0.le
    (show 1 ≤ stretch l by unfold stretch; exact le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨e,A,ht⟩ := hM.inverse hqp hqd hq
  have hz : ‖χ p * rot k l‖ = 1 := by
    rw [norm_mul,rot_norm,mul_one]
    simpa only [Complex.norm_conj] using Grid.character_unit χ hc
  have him := h.compare hp hu hx hrq (ha ((u:ℝ)/↑(d*L:ℕ))) (x' := -((1/l)/(stretch (1/l)*(p*Y))))
    (y' := c/d-l/(stretch l*Y)) (t' := (A:ℝ)/↑(d*L:ℕ)) hu' hv' h₁ h₂ hz e (by
      intro m hm hm'
      rw [he]
      exact inverted f hp hx0 hq.pos hN l hM (ht _ hm hm').1 (ht _ hm hm').2)
  rw [flip_x hp hx0,flip_y hp hy0 hl,slant_packet hl hp hy0,map_mul,Complex.conj_ofReal] at him
  unfold diag response pulled
  simpa only [diag,mul_assoc] using him

end OGP.Model
end
end

section
/-! Choosing the starting point in either part of the correspondence. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Model

variable {N p q d L b c u v r w : ℕ}

lemma coprime_of_eq (h : u ≡ v [MOD d]) (hv : v.Coprime d) : u.Coprime d := by
  rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  exact (ZMod.isUnit_iff_coprime v d).mpr hv

lemma solve_right (hd : 0 < d) (hq : q.Coprime d) (r : ℕ) :
    ∃ u : ℕ, u*q ≡ r [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z,hz⟩ := (ZMod.isUnit_iff_coprime q d).mpr hq
  refine ⟨((r:ZMod d) * ↑z⁻¹).val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← hz,
    mul_assoc,Units.inv_mul,mul_one]

lemma solve_big (hd : 0 < d) (hq : q.Coprime d) (r B : ℕ) :
    ∃ u : ℕ, B ≤ u ∧ u*q ≡ r [MOD d] := by
  obtain ⟨a,ha⟩ := solve_right hd hq r
  refine ⟨a+d*B,le_add_left (Nat.le_mul_of_pos_left B hd),?_⟩
  rw [add_mul]
  have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right d B) q)
  simpa only [add_zero] using ha.add hz

lemma pin (hd : 0 < d) (hl : 0 < L) (hp : 0 < p) (hpl : p.Coprime L)
    (hq : q.Coprime (d*L)) (hr : r.Coprime (d*L)) (hw : w.Coprime d)
    (he : p*r ≡ w + L*b*q [MOD d]) (hc : c*r*w ≡ b [MOD d]) :
    ∃ u v, Match p q d L b c u v := by
  obtain ⟨u,h₁,hu⟩ := solve_big (Nat.mul_pos hd hl) hq r (L*b)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (h₁.trans (Nat.le_mul_of_pos_left u hp))
  rw [add_comm] at hv
  have he₁ := hu.of_dvd (dvd_mul_right d L)
  have he₂ : p*u*q ≡ w + L*b*q [MOD d] := by
    rw [mul_assoc]
    exact ((Nat.ModEq.refl p).mul he₁).trans he
  rw [hv,add_mul] at he₂
  have he₃ : v*q ≡ w [MOD d] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) he₂
  have hvd : v.Coprime d := (Nat.coprime_mul_iff_left.mp (coprime_of_eq he₃ hw)).1
  have hu' := (Nat.coprime_mul_iff_left.mp (coprime_of_eq hu hr)).1
  have hv' : v ≡ p*u [MOD L] := by
    have hz := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right L b)).symm
    simpa only [add_zero,← hv] using (Nat.ModEq.refl v).add hz
  have hvl := coprime_of_eq hv' (hpl.mul_left (hu'.of_dvd_right (dvd_mul_left L d)))
  exact ⟨u,v,hd,hl,hv,hvd.mul_right hvl,
    (((Nat.ModEq.refl c).mul he₁).mul he₃).trans hc⟩

lemma square_start (hd : 0 < d) (hN : 0 < N) (hp : 0 < p) (hpd : p.Coprime d)
    (hpn : p.Coprime N) (hq : q.Coprime (d*(N*d))) (hr : r.Coprime (N*d)) (c : ℕ) :
    ∃ u v, Match p q d (N*d) (c*r*(p*r)) c u v := by
  have hr' := hr.of_dvd_right (dvd_mul_left d N)
  refine pin hd (Nat.mul_pos hN hd) hp (hpn.mul_right hpd) hq
    (hr'.mul_right hr) (hpd.mul_left hr') ?_ (Nat.ModEq.refl _)
  have hz := (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d N) (c*r*(p*r))) q)).symm
  simpa only [add_zero] using (Nat.ModEq.refl (p*r)).add hz

end OGP.Model
end
end

section
/-! Choosing the starting point in either part of the correspondence. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Model

variable {N p q d L b c u v r w : ℕ}

lemma small_unit (hd : 0 < d) (x : ZMod d) :
    ∃ l : ℕ, 0 < l ∧ l ≤ d ∧ (l:ZMod d) = x := by
  let : NeZero d := ⟨hd.ne'⟩
  by_cases h : x.val = 0
  · refine ⟨d,hd,le_rfl,?_⟩
    have he := ZMod.natCast_zmod_val x
    rw [h,Nat.cast_zero] at he
    rw [ZMod.natCast_self]
    exact he
  exact ⟨x.val,Nat.pos_of_ne_zero h,(ZMod.val_lt _).le,ZMod.natCast_zmod_val _⟩

lemma compact_solution (hd : 0 < d) (hb : b.Coprime d) (hq : q.Coprime d)
    (he : 1 ≡ w [MOD N.gcd d]) :
    ∃ l : ℕ, 0 < l ∧ l ≤ d ∧ 1 ≡ w + N*l*b*q [MOD d] := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp he
  have heq : (1:ZMod d) = w + N * ((-N.gcdA d:ℤ) * z:ℤ) := by
    have hu := Nat.gcd_eq_gcd_ab N d
    have ht : (1:ℤ) = w + N * ((-N.gcdA d:ℤ) * z) - d * (N.gcdB d*z) := by
      push_cast at hz
      linear_combination -hz - z*hu
    simpa only [Int.cast_one,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,sub_zero] using congrArg (fun n : ℤ => (n:ZMod d)) ht
  obtain ⟨a,ha⟩ := (ZMod.isUnit_iff_coprime (b*q) d).mpr (hb.mul_left hq)
  obtain ⟨l,hl,hu,ht⟩ := small_unit hd ((((-N.gcdA d:ℤ)*z:ℤ) : ZMod d) * ↑a⁻¹)
  refine ⟨l,hl,hu,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_add,
    show N*l*b*q = N*(l*(b*q)) by ring,Nat.cast_mul,Nat.cast_mul l,ht,← ha,
    mul_assoc,Units.inv_mul,mul_one]
  exact heq

lemma unit_start (hd : 0 < d) (hN : 0 < N) (hq : q.Prime) (hqd : d < q)
    (hqN : N < q) (hb : b.Coprime d) (hw : w.Coprime d)
    (he : 1 ≡ w [MOD N.gcd d]) (hc : c*w ≡ b [MOD d]) :
    ∃ L, 0 < L ∧ N ∣ L ∧ L ≤ N*d ∧ ∃ u v, Match 1 q d L b c u v := by
  have hq' := MaassReduction.Harcos.Crt.prime_coprime hq hd hqd
  have hq'' := MaassReduction.Harcos.Crt.prime_coprime hq hN hqN
  obtain ⟨l,hl,hu,hz⟩ := compact_solution hd hb hq' he
  have ht := MaassReduction.Harcos.Crt.prime_coprime hq hl (hu.trans_lt hqd)
  refine ⟨N*l,Nat.mul_pos hN hl,dvd_mul_right _ _,Nat.mul_le_mul_left _ hu,?_⟩
  refine pin (r:=1) hd (Nat.mul_pos hN hl) one_pos (Nat.coprime_one_left _)
    (hq'.mul_right (hq''.mul_right ht)) (Nat.coprime_one_left _) hw hz ?_
  simpa only [mul_one] using hc

end OGP.Model
end
end

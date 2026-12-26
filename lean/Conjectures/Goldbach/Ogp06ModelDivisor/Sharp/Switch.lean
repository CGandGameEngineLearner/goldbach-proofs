import Conjectures.Goldbach.Ogp06ModelDivisor.Sharp.Fejer

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


lemma Mesh.switch (h : Mesh k R M) (f : Form N k χ a) (hn : ¬ CM a)
    (hD : 0 < D) (hx : Ready N k a D R X) (hy : Ready N k a D R Y)
    (hd : 0 < d) (hs : (↑(d*(N*d):ℕ):ℝ) ≤ R) (hu : u.Coprime d) (b : ℕ) :
    |smoothAP k a X R M d b - smoothAP k a Y R M d (b*u)| ≤ (4*cap*D)/R := by
  obtain ⟨B,_,hb⟩ := energy f.wave
  have hr := h.pos
  have he := hx.valid h.one hs
  have he' := hy.valid h.one hs
  have hw : Nearby M (samples k a X R d b) (samples k a Y R d (b*u))
      (D/R^(threshold k) + D/R^(threshold k)) := by
    intro i hi j hj
    have ht := h.dense hi hj
    exact (mode_diff hx.input hy.input f hn hx.pos hy.pos hd he he' hu b (ht.trans hx.scale)
      (ht.trans hy.scale)).trans (add_le_add
      (div_le_div_of_nonneg_left hD.le (by positivity) hx.scale)
      (div_le_div_of_nonneg_left hD.le (by positivity) hy.scale))
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    hb.interpolate hx.pos hd,hb.interpolate hy.pos hd]
  refine (hw.total h.mp ?_).trans (h.release hD)
  intro r _
  have ht := valAt_bd h.one k (point M R r)
  rw [table,abs_of_nonneg ht.1]
  exact ht.2

def error (k : ℕ) (D B : ℝ) := (toll k+2)*B+4*cap*D+(toll k+3)*B

lemma error_pos (k : ℕ) (hD : 0 < D) (hB : 0 < B) : 0 < error k D B := by
  have hc := cap_pos
  have ht := toll_pos k
  unfold error
  positivity

lemma Mesh.one_side (h : Mesh k R M) (f : Form N k χ a) (hn : ¬ CM a)
    (g : Budget k a B) (hD : 0 < D) (hx : Ready N k a D R X) (hy : Ready N k a D R Y)
    (hd : 0 < d) (hs : (↑(d*(N*d):ℕ):ℝ) ≤ R) (hu : u.Coprime d) (b : ℕ) :
    ap (wt k a) d b X - ap (wt k a) d (b*u) ((1+2/R)*Y) ≤ error k D B/R := by
  have hs₁ := g.low h f hx.pos d b
  have hs₂ := g.high h f hy.pos d (b*u)
  have hh := (le_abs_self _).trans (h.switch f hn hD hx hy hd hs hu b)
  rw [error,add_div,add_div]
  linarith only [hs₁,hs₂,hh]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def height (k : ℕ) := threshold k * 400 + 1

structure Precision (N k : ℕ) (a : ℕ → ℂ) (C R : ℝ) : Prop where
  big : 8 ≤ R
  shift : ∀ X Y : ℝ, R^(height k) ≤ X → R^(height k) ≤ Y →
    ∀ d : ℕ, 0 < d → (↑(d*(N*d):ℕ):ℝ) ≤ R →
    ∀ u : ℕ, u.Coprime d → ∀ b : ℕ, ap (wt k a) d b X - ap (wt k a) d (b*u) Y ≤ C/R

set_option maxRecDepth 4096 in
lemma large_ready (hr : 8 ≤ R) (hu : ∀ Y ≥ R, Tilted N k a D Y)
    (hx : (R^(threshold k))^400 ≤ X) : Ready N k a D R X := by
  have h₁ : 1 ≤ R := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have ht := (le_self_pow₀ h₁ (threshold_pos k).ne').trans
    ((le_self_pow₀ (one_le_pow₀ h₁) (by decide : 400 ≠ 0)).trans hx)
  have hx' := h₀.trans_le ht
  refine ⟨hx',?_,hu X ht⟩
  have hp : 0 ≤ size X := by unfold size;positivity
  exact (pow_le_pow_iff_left₀ (by positivity) hp (by decide : 400 ≠ 0)).mp
    (by rwa [size_pow hx'.le])

set_option maxRecDepth 4096 in
theorem precision (f : Form N k χ a) (hn : ¬ CM a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, Precision N k a C R := by
  obtain ⟨B,g⟩ := budget f
  obtain ⟨D,hD,h⟩ := tilted f
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  refine ⟨error k D B,error_pos k hD g.pos,?_⟩
  filter_upwards [fine_mesh k,eventually_ge_atTop A] with R hm hr
  refine ⟨hm.big,fun X Y hx hy d hd hs u hu b => ?_⟩
  have hR := hm.pos
  have h₁ : 0 < 1+2/R := by positivity
  have h₂ : 1+2/R ≤ R := by linarith only [hm.big,div_le_self (by norm_num : (0:ℝ) ≤ 2) hm.one]
  have ht (Z : ℝ) (hz : R ≤ Z) := hA Z (hr.trans hz)
  have hx' := large_ready hm.big ht (X:=X) (by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hm.one (by unfold height;omega)).trans hx)
  have hy' := large_ready hm.big ht (X:=Y/(1+2/R)) (by
    rw [le_div_iff₀ h₁,← pow_mul]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      ((pow_succ _ _).symm.le.trans hy))
  have ht' := hm.one_side f hn g hD hx' hy' hd hs hu b
  rwa [mul_div_cancel₀ _ h₁.ne'] at ht'

lemma ap_eq {W : ℕ → ℝ} (X : ℝ) (he : u ≡ v [MOD d]) :
    ap W d u X = ap W d v X := by
  have ht : part W d u = part W d v := by
    funext n
    have hh : n ≡ u [MOD d] ↔ n ≡ v [MOD d] :=
      ⟨fun h => h.trans he,fun h => h.trans he.symm⟩
    simp only [part,select,hh]
  rw [ap,ap,ht]

lemma Precision.both (h : Precision N k a C R) (hx : R^(height k) ≤ X)
    (hy : R^(height k) ≤ Y) (hd : 0 < d) (hs : (↑(d*(N*d):ℕ):ℝ) ≤ R)
    (hu : u.Coprime d) (b : ℕ) :
    |ap (wt k a) d b X - ap (wt k a) d (b*u) Y| ≤ C/R := by
  refine abs_sub_le_iff.mpr ⟨h.shift X Y hx hy d hd hs u hu b,?_⟩
  obtain ⟨w,hw⟩ := solve_right hd hu 1
  have hw' := (Nat.coprime_mul_iff_left.mp (coprime_of_eq hw (Nat.coprime_one_left _))).1
  have he : b*u*w ≡ b [MOD d] := by
    rw [mul_assoc,mul_comm u w]
    simpa only [mul_one] using hw.mul_left b
  have hm := h.shift Y X hy hx d hd hs w hw' (b*u)
  rwa [ap_eq X he] at hm

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid DeltaShift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k i j r d b u v n M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R T J B C D E X Y Z x y η : ℝ}


def mean (W : ℕ → ℝ) := limUnder atTop fun X : ℕ => (∑ n ∈ Icc 1 X, W n)/(X:ℝ)

def HasMean (W : ℕ → ℝ) (m : ℝ) := Tendsto (normSum W) atTop (𝓝 m)

lemma HasMean.id {W : ℕ → ℝ} {m : ℝ} (h : HasMean W m) : mean W = m := by
  have hn : Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, W n)/(X:ℝ)) atTop (𝓝 m) := by
    simpa only [Function.comp_def,normSum,Nat.floor_natCast] using
      (show Tendsto _ _ _ from (show Tendsto (normSum W) atTop (𝓝 m) from h).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact hn.limUnder_eq

lemma HasMean.unique {W : ℕ → ℝ} {m : ℝ} (h : HasMean W m) : HasMean W (mean W) := by
  rwa [h.id]

lemma ap_limit (f : Form N k χ a) (hn : ¬ CM a) (hd : 0 < d) (b : ℕ) :
    HasMean (part (wt k a) d b) (mean (part (wt k a) d b)) := by
  obtain ⟨C,_,h⟩ := precision f hn
  suffices Cauchy (map (ap (wt k a) d b) atTop) by
    obtain ⟨m,hm⟩ := cauchy_iff_exists_le_nhds.mp this
    exact HasMean.unique (m:=m) hm
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨R,hr,hs,he⟩ := (h.and ((eventually_ge_atTop (↑(d*(N*d):ℕ):ℝ)).and
    (((tendsto_const_nhds (x:=C)).div_atTop (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id)).eventually
      (gt_mem_nhds hε)))).exists
  refine ⟨ap (wt k a) d b '' Set.Ici (R^(height k)),?_,?_⟩
  · exact mem_map.mpr (mem_of_superset (eventually_ge_atTop _) fun X hx => ⟨X,hx,rfl⟩)
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
  have hh := hr.both hx hy hd hs (Nat.coprime_one_left _) b
  rw [mul_one] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt he

lemma mean_mul (f : Form N k χ a) (hn : ¬ CM a) (hd : 0 < d) (hu : u.Coprime d) (b : ℕ) :
    mean (part (wt k a) d b) = mean (part (wt k a) d (b*u)) := by
  obtain ⟨C,_,h⟩ := precision f hn
  let U := ap (wt k a) d b
  let V := ap (wt k a) d (b*u)
  have hx : Tendsto U atTop (𝓝 (mean (part (wt k a) d b))) := ap_limit f hn hd b
  have hy : Tendsto V atTop (𝓝 (mean (part (wt k a) d (b*u)))) := ap_limit f hn hd (b*u)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x:=C)).div_atTop (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id)) ?_
  filter_upwards [h,eventually_ge_atTop (↑(d*(N*d):ℕ):ℝ)] with R hr hs
  refine le_of_tendsto (hx.sub hy).abs ?_
  filter_upwards [eventually_ge_atTop (R^(height k))] with X hX
  exact hr.both hX hX hd hs hu b

def Accurate (N k : ℕ) (a : ℕ → ℂ) (C R : ℝ) := ∀ X : ℝ, R^(height k) ≤ X →
  ∀ d : ℕ, 0 < d → (↑(d*(N*d):ℕ):ℝ) ≤ R → ∀ b : ℕ,
    |ap (wt k a) d b X - mean (part (wt k a) d b)| ≤ C/R

theorem sharp (f : Form N k χ a) (hn : ¬ CM a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, Accurate N k a C R := by
  obtain ⟨C,hc,h⟩ := precision f hn
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with R hR X hx d hd hs b
  have ht : Tendsto (ap (wt k a) d b) atTop (𝓝 (mean (part (wt k a) d b))) := ap_limit f hn hd b
  refine le_of_tendsto (ht.const_sub _).abs ?_
  filter_upwards [eventually_ge_atTop (R^(height k))] with Y hy
  simpa only [mul_one] using hR.both hx hy hd hs (Nat.coprime_one_left _) b

end OGP.Model
end
end

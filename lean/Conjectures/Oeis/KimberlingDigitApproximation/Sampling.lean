import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Character
import Conjectures.Oeis.KimberlingDigitApproximation.Profiles

/-! A uniform sublinear modulus for functions with bounded mixed-scale residual. -/
namespace DigitRank
noncomputable section
open Filter Topology

abbrev IntSeq := ℕ → ℤ

def Steps (u : IntSeq) (D : ℕ) : Prop :=
  ∀ n : ℕ, |u (n+1) - u n| ≤ D

def Control (g : IntSeq) (D : ℕ) : Prop :=
  Steps g D ∧ ∀ n : ℕ, |g n + g (n/2) + g (n/3)| ≤ D

variable {u g : IntSeq} {D : ℕ} {p : ℝ}

theorem Steps.span (h : Steps u D) (i j L : ℕ) (hi : i ≤ j+L) (hj : j ≤ i+L) :
    |u i - u j| ≤ (D:ℤ)*L := by
  have hx (n m : ℕ) : |u (n+m)-u n| ≤ (D:ℤ)*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := h (n+m)
      rw [← Nat.add_assoc,Nat.cast_succ,mul_add,mul_one,abs_le]
      rw [abs_le] at ih this
      omega
  rcases le_total i j with h'|h'
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [abs_sub_comm]
    exact (hx i m).trans (by gcongr; omega)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h'
    exact (hx j m).trans (by gcongr; omega)

def AdmissiblePower (p : ℝ) := 0 < p ∧ p < 1 ∧ 1/(2:ℝ)^p + 1/(3:ℝ)^p ≤ 1

theorem exists_power : ∃ p, AdmissiblePower p := by
  have cont (x : ℝ) (hx : 0 < x) : Continuous (fun t : ℝ => 1/x^t) :=
    continuous_const.div (Real.continuous_const_rpow hx.ne')
      (fun t => (Real.rpow_pos_of_pos hx t).ne')
  have hc := (cont 2 (by norm_num)).add (cont 3 (by norm_num))
  have hs : ∀ᶠ p : ℝ in 𝓝[<] (1:ℝ), 1/(2:ℝ)^p + 1/(3:ℝ)^p < 1 :=
    ((hc.tendsto 1).eventually (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ p : ℝ in 𝓝[<] (1:ℝ), 0 < p :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨p,hl,hr,h⟩ := (hp.and (eventually_mem_nhdsWithin.and hs)).exists
  exact ⟨p,hl,hr,h.le⟩

theorem AdmissiblePower.split (h : AdmissiblePower p) (w : ℕ) :
    ((↑(w/2:ℕ):ℝ)^p + (↑(w/3:ℕ):ℝ)^p) ≤ (w:ℝ)^p := by
  have bound (d : ℕ) (hd : 0 < d) : (↑(w/d:ℕ):ℝ)^p ≤ (w:ℝ)^p * (1/(d:ℝ)^p) := by
    rw [← mul_div_assoc, mul_one, ← Real.div_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ h.1.le
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self w d
  have hh := add_le_add (bound 2 (by decide)) (bound 3 (by decide))
  rw [← mul_add] at hh
  refine hh.trans (mul_le_of_le_one_right (by positivity) ?_)
  simpa only [Nat.cast_ofNat] using h.2.2

theorem Control.modulus (h : Control g D) (hp : AdmissiblePower p)
    (w : ℕ) (hw : 0 < w) (i j : ℕ) (hi : i ≤ j+w+1) (hj : j ≤ i+w+1) :
    |(g i : ℝ)-g j| + 2*D ≤ 5*D*(w:ℝ)^p := by
  induction w using Nat.strong_induction_on generalizing i j with
  | ind w ih =>
    by_cases hs : w < 3
    · have hb := h.1.span i j 3 (by omega) (by omega)
      have hb' : |(g i:ℝ)-g j| ≤ D*(3:ℝ) := by exact_mod_cast hb
      have h' : (1:ℝ) ≤ w := by exact_mod_cast hw
      nlinarith [Real.one_le_rpow h' hp.1.le]
    have ha := ih (w/2) (by omega) (by omega) (i/2) (j/2) (by omega) (by omega)
    have hb := ih (w/3) (by omega) (by omega) (i/3) (j/3) (by omega) (by omega)
    have he (n : ℕ) : |(g n:ℝ)+g (n/2)+g (n/3)| ≤ D := by exact_mod_cast h.2 n
    have hc := abs_le.mp (he i)
    have hd := abs_le.mp (he j)
    have h' := mul_le_mul_of_nonneg_left (hp.split w) (show (0:ℝ) ≤ 5*D by positivity)
    rw [← le_sub_iff_add_le,abs_le] at ha hb ⊢
    constructor <;> linarith

end
end DigitRank

/-! A counting discrepancy may be sampled along a nonuniform inverse sequence.
Controlling the distortion of each integer division suffices. -/
namespace DigitRank
noncomputable section

def embed (u : IntSeq) : Seq := fun i => (u i : ℂ)

structure Tracks (u g : IntSeq) (x : ℕ → ℕ) (M : ℕ) : Prop where
  pos : 0 < M
  steps : Steps u M
  near : ∀ n, |u n - g (x n)| ≤ M
  twist : ∀ n d, d = 2 ∨ d = 3 →
    |(↑(x (n/d)) : ℤ) - ↑(x n/d:ℕ)| ≤ M + |u n| + |u (n/d)|
  cover : ∀ i, ∃ n, n ≤ 3*i ∧ |g i| ≤ |u n| + M

variable {u g : IntSeq} {x : ℕ → ℕ} {D M k : ℕ} {p C a : ℝ}

theorem norm_embed (u : IntSeq) (n : ℕ) : ‖embed u n‖ = |(u n:ℝ)| := by
  simp [embed]

theorem Steps.localBound (h : Steps u M) : localBound (embed u) := by
  intro L
  refine ⟨M*(L:ℝ),by positivity,fun i j hi hj => ?_⟩
  change ‖(u i:ℂ)-u j‖ ≤ _
  rw [← Int.cast_sub]
  have hv := norm_embed (fun _ => u i - u j) 0
  change ‖((u i-u j:ℤ):ℂ)‖ = _ at hv
  rw [hv]
  exact_mod_cast h.span i j L hi hj

theorem Steps.initial (h : Steps u M) (hk : 2 ≤ k) : small k ((k:ℝ)^(2:ℝ)) (embed u) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  refine ⟨k, M + |(u 0:ℝ)|,hk'.le,?_,by positivity,?_⟩
  · simpa using Real.rpow_lt_rpow_of_exponent_lt hk' (by norm_num : (1:ℝ)<2)
  intro j n hn
  rw [norm_embed,add_mul]
  have hl : |(u n:ℝ)-u 0| ≤ M*(k:ℝ)^j := by
    exact_mod_cast h.span n 0 (k^j) (by omega) (by omega)
  have hs := le_mul_of_one_le_right (abs_nonneg (u 0:ℝ)) (one_le_pow₀ hk'.le (n:=j))
  linarith [abs_sub_abs_le_abs_sub (u n:ℝ) (u 0)]

theorem Tracks.bound (h : Tracks u g x M) (hg : Control g D) (hp : AdmissiblePower p)
    (n : ℕ) (w : ℕ) (hw : M + |u n| + |u (n/2)| ≤ (w:ℤ))
    (hw' : M + |u n| + |u (n/3)| ≤ (w:ℤ)) :
    ‖residual (embed u) n‖ ≤ 3*M + D + 10*D*(w:ℝ)^p := by
  have hm := h.pos
  have hw0 : 0 < w := by
    have := abs_nonneg (u n)
    have := abs_nonneg (u (n/2))
    omega
  have span (d : ℕ) (hd : d = 2 ∨ d = 3) :
      |(g (x (n/d)):ℝ)-g (x n/d)| ≤ 5*D*(w:ℝ)^p := by
    have hh : |(x (n/d):ℤ) - ↑(x n/d:ℕ)| ≤ w := by
      refine (h.twist n d hd).trans ?_
      rcases hd with rfl|rfl <;> assumption
    rw [abs_le] at hh
    exact le_of_add_le_of_nonneg_left
      (hg.modulus hp w hw0 (x (n/d)) (x n/d) (by omega) (by omega)) (by positivity)
  have aux (i : ℕ) : |(u i:ℝ)-g (x i)| ≤ M := by exact_mod_cast h.near i
  have ha := abs_le.mp (aux n)
  have hb := abs_le.mp (aux (n/2))
  have hc := abs_le.mp (aux (n/3))
  have hd := abs_le.mp (span 2 (Or.inl rfl))
  have he := abs_le.mp (span 3 (Or.inr rfl))
  have hf : |(g (x n):ℝ) + g (x n/2) + g (x n/3)| ≤ D := by exact_mod_cast hg.2 _
  rw [abs_le] at hf
  have hq : residual (embed u) = embed (fun i => u i + u (i/2) + u (i/3)) := by
    ext1
    simp [residual,embed]
  rw [hq,norm_embed]
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem Tracks.improve (h : Tracks u g x M) (hg : Control g D) (hp : AdmissiblePower p)
    (ha : 1 ≤ a) (hC : 0 ≤ C) (hb : box k a C (embed u)) :
    box k (a^p) (3*M+D+10*D*(M+2*C)^p) (residual (embed u)) := by
  intro j n hn
  let w := M + (u n).natAbs + max (u (n/2)).natAbs (u (n/3)).natAbs
  have hl := le_max_left (u (n/2)).natAbs (u (n/3)).natAbs
  have hr := le_max_right (u (n/2)).natAbs (u (n/3)).natAbs
  have hw₁ : M + |u n| + |u (n/2)| ≤ (w:ℤ) := by
    unfold w
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
    exact_mod_cast Nat.add_le_add_left hl _
  have hw₂ : M + |u n| + |u (n/3)| ≤ (w:ℤ) := by
    unfold w
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
    exact_mod_cast Nat.add_le_add_left hr _
  refine (h.bound hg hp n w hw₁ hw₂).trans ?_
  have he (t : ℕ) (ht : t ≤ n) : ((u t).natAbs:ℝ) ≤ C * a^j := by
    have hh := hb j t (ht.trans hn)
    rw [norm_embed] at hh
    simpa using hh
  have hw : (w:ℝ) ≤ (M + 2*C) * a^j := by
    have hm : (M:ℝ) ≤ M*a^j := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
    unfold w
    push_cast
    rw [add_mul]
    have h₂ := he _ (Nat.div_le_self n 2)
    have h₃ := he _ (Nat.div_le_self n 3)
    linarith [he n le_rfl,max_le h₂ h₃]
  have hapos : 0 < a := by linarith
  rw [add_mul, mul_assoc (10*(D:ℝ)), ← Real.rpow_natCast (a^p) j, ← Real.rpow_mul hapos.le]
  refine add_le_add (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow ha (mul_nonneg hp.1.le (by positivity)))) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := Real.rpow_le_rpow (by positivity) hw hp.1.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast a j, ← Real.rpow_mul hapos.le,
    mul_comm (j:ℝ)] at h'
  exact h'

end
end DigitRank

/-! Constructing a finite-dimensional kernel from finite digit data. -/
namespace DigitRank
noncomputable section
open Finset

def sectionMap (k r : ℕ) : Module.End ℂ Seq where
  toFun u n := u (k*n+r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def primitive : Module.End ℂ Seq where
  toFun u n := ∑ i ∈ range n, u i
  map_add' u v := by ext1; exact sum_add_distrib
  map_smul' a u := by
    ext1 n
    change (∑ i ∈ range n, a • u i) = a • ∑ i ∈ range n, u i
    rw [Finset.smul_sum]

def diff (u : Seq) : Seq := fun n => u (n+1) - u n

variable {u v : Seq} {k : ℕ}

theorem Stable.plus {V W : Submodule ℂ Seq} (hv : Stable k V) (hw : Stable k W) :
    Stable k (V ⊔ W) := by
  intro f hf r hr
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  exact Submodule.add_mem_sup (hv _ hx r hr) (hw _ hy r hr)

theorem Regular.add (hu : Regular k u) (hv : Regular k v) : Regular k (u+v) := by
  obtain ⟨V,hV,hs,hm⟩ := hu
  obtain ⟨W,hW,ht,hn⟩ := hv
  exact ⟨_,inferInstanceAs (FiniteDimensional ℂ ↥(V ⊔ W)),hs.plus ht,
    Submodule.add_mem_sup hm hn⟩

theorem Regular.smul (hu : Regular k u) (a : ℂ) : Regular k (a • u) := by
  obtain ⟨V,hV,hs,hm⟩ := hu
  exact ⟨V,hV,hs,V.smul_mem a hm⟩

theorem of_generators (S : Set Seq) (h : S.Finite) (hu : u ∈ S)
    (hs : ∀ v ∈ S, ∀ r < k, sectionMap k r v ∈ Submodule.span ℂ S) : Regular k u := by
  let V := Submodule.span ℂ S
  refine ⟨V,FiniteDimensional.span_of_finite ℂ h,?_,Submodule.subset_span hu⟩
  intro v hv r hr
  have hl : V ≤ V.comap (sectionMap k r) :=
    Submodule.span_le.mpr (fun f hf => hs f hf r hr)
  exact hl hv

theorem Regular.affine (k : ℕ) (a b : ℂ) : Regular k (fun n => a*n + b) := by
  let S : Set Seq := {fun n : ℕ => (n:ℂ),fun _ => 1}
  let V := Submodule.span ℂ S
  have base : (fun n : ℕ => (n:ℂ)) ∈ V := Submodule.subset_span (by simp [S])
  have one : (fun _ => (1:ℂ)) ∈ V := Submodule.subset_span (by simp [S])
  have lin (c d : ℂ) : (fun n : ℕ => c * n + d) ∈ V := by
    have he : (fun n : ℕ => c*n+d) =
        c • (fun n : ℕ => (n:ℂ)) + d • (fun _ : ℕ => (1:ℂ)) := by ext1; simp
    rw [he]
    exact V.add_mem (V.smul_mem c base) (V.smul_mem d one)
  have hf : S.Finite := Set.finite_singleton _ |>.insert _
  refine ⟨V, FiniteDimensional.span_of_finite ℂ hf, ?_,lin a b⟩
  intro u hu r hr
  have hl : V ≤ V.comap (sectionMap k r) := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|h)
    · change (fun n : ℕ => (↑(k*n+r):ℂ)) ∈ V
      push_cast
      exact lin k r
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact one
  exact hl hu

private theorem blocks (u : Seq) (k n r : ℕ) :
    primitive u (k*n+r) =
      ∑ i ∈ range k, primitive (sectionMap k i u) n + ∑ i ∈ range r, u (k*n+i) := by
  have h (m : ℕ) : primitive u (k*m) = ∑ i ∈ range k, primitive (sectionMap k i u) m := by
    induction m with
    | zero => simp [primitive]
    | succ m ih =>
      rw [Nat.mul_succ]
      simp only [primitive,LinearMap.coe_mk,AddHom.coe_mk] at ih ⊢
      rw [sum_range_add,ih]
      simp only [sum_range_succ,sum_add_distrib]
      rfl
  simpa only [primitive,LinearMap.coe_mk,AddHom.coe_mk] using
    (sum_range_add u (k*n) r).trans (congrArg (· + ∑ i ∈ range r, u (k*n+i)) (h n))

theorem Regular.primitive (hu : Regular k u) : Regular k (DigitRank.primitive u) := by
  obtain ⟨V,hV,hs,hm⟩ := hu
  let P := DigitRank.primitive
  refine ⟨V ⊔ V.map P, inferInstance, ?_,Submodule.mem_sup_right ⟨_,hm,rfl⟩⟩
  intro w hw r hr
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  have h : (fun n => P y (k*n+r)) =
      (∑ i ∈ range r, sectionMap k i y) + P (∑ i ∈ range k, sectionMap k i y) := by
    ext1 n
    rw [map_sum, Pi.add_apply]
    conv_rhs => rw [add_comm]
    simp only [Seq, Finset.sum_apply]
    exact blocks y k n r
  have hv (d : ℕ) (hd : d ≤ k) : (∑ i ∈ range d, sectionMap k i y) ∈ V :=
    V.sum_mem fun i hi => hs y hy i ((mem_range.mp hi).trans_le hd)
  have ht : (fun n => P y (k*n+r)) ∈ V ⊔ V.map P := by
    rw [h]
    exact Submodule.add_mem_sup (hv r hr.le) ⟨_,hv k le_rfl,rfl⟩
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hs x hx r hr)) ht

theorem Regular.of_diff (hu : Regular k (diff u)) : Regular k u := by
  have h : u = DigitRank.primitive (diff u) + (fun _ => 0 * (0:ℂ) + u 0) := by
    ext1 n
    change u n = (∑ i ∈ range n, (u (i+1)-u i)) + _
    rw [sum_range_sub]
    ring
  have hc : Regular k (fun _ => 0 * (0:ℂ) + u 0) := by
    simpa using Regular.affine k 0 (u 0)
  exact h.symm ▸ (Regular.add (Regular.primitive hu) hc)

end
end DigitRank

/-! Uniform errors are invisible to every power threshold greater than one.
This also handles a regular approximation to a sequence with bounded increments. -/
namespace DigitRank
noncomputable section

def uniform : Submodule ℂ Seq := by
  refine ⟨⟨⟨{u | ∃ D : ℝ, ∀ n, ‖u n‖ ≤ D},?_⟩,?_⟩,?_⟩
  · rintro u v ⟨D,h⟩ ⟨E,g⟩
    exact ⟨D+E,fun n => (norm_add_le _ _).trans (add_le_add (h n) (g n))⟩
  · exact ⟨0,by simp⟩
  · rintro z u ⟨D,h⟩
    refine ⟨‖z‖*D,fun n => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

def Approx (k : ℕ) (u : Seq) : Prop :=
  ∃ v, Regular k v ∧ u-v ∈ uniform

variable {u v : Seq} {k : ℕ} {R : ℝ} {z : ℂ}

theorem small.sub (hu : small k R u) (hv : small k R v) : small k R (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem small.cancel (hu : small k R (z • u)) (hz : z ≠ 0) : small k R u := by
  simpa only [inv_smul_smul₀ hz] using hu.smul z⁻¹

theorem small.rebase (h : small k R u) {l : ℕ} (hl : l ≤ k) : small l R u := by
  obtain ⟨a,C,ha,hr,hC,hb⟩ := h
  exact ⟨a,C,ha,hr,hC,fun j n hn => hb _ n (hn.trans (Nat.pow_le_pow_left hl j))⟩

theorem small.of_uniform (hr : 1 < R) (h : u ∈ uniform) : small k R u := by
  obtain ⟨_,h⟩ := h
  exact small.const hr h

theorem Regular.approx (hu : Regular k u) : Approx k u :=
  ⟨u,hu,by simp⟩

theorem Regular.sub (hu : Regular k u) (hv : Regular k v) : Regular k (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem uniform_le (k : ℕ) (hr : 1 < R) : uniform ≤ admissible k hr := by
  rintro u ⟨D,h⟩
  refine ⟨?_,small.const (C:=D+D+D) hr (fun i => ?_)⟩
  · intro _
    have := (norm_nonneg _).trans (h 0)
    exact ⟨D+D,by positivity,fun i j _ _ => (norm_sub_le _ _).trans (add_le_add (h i) (h j))⟩
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h _) (h _))) (h _))

theorem Approx.reflection (hu : Approx k u)
    (hk : 2 ≤ k) (hr : 1 < R) (hl : localBound u) (hs : small k R (residual u)) :
    small k R u := by
  obtain ⟨v,hv,h⟩ := hu
  have hw : v ∈ admissible k hr := by
    simpa only [sub_sub_cancel] using
      (admissible k hr).sub_mem (show u ∈ admissible k hr from ⟨hl,hs⟩) (uniform_le k hr h)
  simpa only [sub_add_cancel] using
    (small.of_uniform hr h).add (hv.reflection hk hr hw.1 hw.2)

theorem Regular.reflect_near (hv : Regular k v) (hk : 2 ≤ k) (hr : 1 < R)
    (hu : u ∈ admissible k hr) (he : u - v ∈ uniform) : small k R u :=
  Approx.reflection ⟨v,hv,he⟩ hk hr hu.1 hu.2

end
end DigitRank

/-! Reflection iterated along an approximate sampling map. -/
namespace DigitRank
noncomputable section
open Filter Topology

variable {u g : IntSeq} {x : ℕ → ℕ} {D M k : ℕ} {p s : ℝ}

theorem Tracks.shrink (h : Tracks u g x M) (hg : Control g D) (hp : AdmissiblePower p)
    (hk : 2 ≤ k) (hr : Approx k (embed u))
    (hs : 0 < s) (hb : small k ((k:ℝ)^s) (embed u)) :
    small k ((k:ℝ)^(s*p)) (embed u) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hq := Real.one_lt_rpow hk' (mul_pos hs hp.1)
  apply hr.reflection hk hq h.steps.localBound
  obtain ⟨a,C,ha,hlt,hC,hbox⟩ := hb
  refine ⟨a^p,_,Real.one_le_rpow ha hp.1.le,?_,?_,h.improve hg hp ha hC hbox⟩
  · rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_lt_rpow (by linarith) hlt hp.1
  · positivity

theorem Tracks.slow (h : Tracks u g x M) (hg : Control g D)
    (hk : 2 ≤ k) (hr : Approx k (embed u)) (hs : 0 < s) :
    small k ((k:ℝ)^s) (embed u) := by
  obtain ⟨p,hp⟩ := exists_power
  have hx (i : ℕ) : small k ((k:ℝ)^(2*p^i)) (embed u) := by
    induction i with
    | zero => simpa only [pow_zero,mul_one] using h.steps.initial hk
    | succ i ih =>
      rw [pow_succ,← mul_assoc]
      exact h.shrink hg hp hk hr (mul_pos (by norm_num) (pow_pos hp.1 _)) ih
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le hp.2.1).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds hs)).exists
  obtain ⟨a,C,ha,hlt,hC,hb⟩ := hx i
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  exact ⟨a,C,ha,hlt.trans (Real.rpow_lt_rpow_of_exponent_lt hk' hi),hC,hb⟩

def Excursions (g : IntSeq) :=
  ∃ (s : ℝ) (L : ℕ), 0 < s ∧ ∀ N : ℕ, L ≤ N →
    ∃ i : ℕ, N/3 ≤ i ∧ i ≤ N ∧ (i:ℝ)^s < |(g i:ℝ)|

theorem Tracks.visible (h : Tracks u g x M) (he : Excursions g) (hk : 2 ≤ k) :
    ∃ s : ℝ, 0 < s ∧ ¬ small k ((k:ℝ)^s) (embed u) := by
  obtain ⟨s,L,hs,hl⟩ := he
  refine ⟨s,hs,?_⟩
  rintro ⟨a,C,ha,hlt,hC,hb⟩
  have hk' : 1 < k := by omega
  have ha' : 0 < a := by linarith
  have hq := (one_lt_div ha').mpr hlt
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C*a^4+M) hq
  obtain ⟨l,hl'⟩ := pow_unbounded_of_one_lt L hk'
  let j := max m l
  have h₁ : L ≤ k^(j+2) :=
    hl'.le.trans (pow_le_pow_right₀ (by omega) (by unfold j; omega))
  obtain ⟨i,hi,hi',hi''⟩ := hl _ h₁
  have hk2 : 3 ≤ k^2 := by nlinarith
  have hik : k^j ≤ i := by
    have : 3 * k^j ≤ k^(j+2) := by rw [pow_add,mul_comm]; gcongr
    omega
  obtain ⟨n,hn,hg'⟩ := h.cover i
  have hn' : n ≤ k^(j+4) := by
    calc
      _ ≤ 3*i := hn
      _ ≤ k^2 * k^(j+2) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; omega
  have h₂ := hb _ _ hn'
  rw [norm_embed,pow_add] at h₂
  have h₃ : |(g i:ℝ)| ≤ |(u n:ℝ)| + M := by exact_mod_cast hg'
  have h₄ : ((k:ℝ)^s)^j ≤ (i:ℝ)^s := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),mul_comm,Real.rpow_mul (by positivity),
      Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hik) hs.le
  have h₅ := hm.trans_le (pow_le_pow_right₀ hq.le (show m ≤ j from le_max_left _ _))
  rw [div_pow,lt_div_iff₀ (pow_pos ha' _)] at h₅
  have h₆ : (M:ℝ) ≤ M*a^j := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
  linarith only [h₂,h₃,h₄,h₅,h₆,hi'']

theorem Tracks.no_approx (h : Tracks u g x M) (hg : Control g D) (he : Excursions g)
    (hk : 2 ≤ k) : ¬ Approx k (embed u) := by
  obtain ⟨s,hs,hn⟩ := h.visible he hk
  exact fun hr => hn (h.slow hg hk hr hs)

theorem Tracks.irregular (h : Tracks u g x M) (hg : Control g D) (he : Excursions g)
    (hk : 2 ≤ k) : ¬ Regular k (embed u) :=
  fun hr => h.no_approx hg he hk hr.approx

end
end DigitRank

/-! A polynomial-size real signal with a small mixed residual and its value
at half scale are linearly independent even modulo smaller signals. -/
namespace DigitRank
noncomputable section
open Filter Topology

variable {u : Seq} {z a b : ℂ} {R : ℝ}

theorem small.adjoint {k : ℕ} (h : small k R u) : small k R (star u) := by
  obtain ⟨r,D,hr,hr',hd,h⟩ := h
  exact ⟨r,D,hr,hr',hd,fun j i hi => by simpa using h j i hi⟩

private theorem real_mode (hu : star u = u) (hn : ¬ small 2 R u)
    (h : small 2 R (dilate 2 u - z • u)) : star z = z := by
  have hd : star (dilate 2 u) = dilate 2 u := by
    ext1 n
    exact congrFun hu (2*n)
  have h' := h.adjoint
  rw [star_sub,star_smul,hu,hd] at h'
  have hh := h.sub h'
  rw [sub_sub_sub_cancel_left,← sub_smul] at hh
  by_contra he
  exact hn (hh.cancel (sub_ne_zero.mpr he))

private theorem harmonic_eigen {H : ℝ → ℂ} (he : Eigen H 2 z) (hz : 1 < ‖z‖)
    (hh : ∀ t : ℝ, H t + H (t/2) + H (t/3) = 0) :
    Eigen H 3 (-z/(1+z)) := by
  have hn : 1+z ≠ 0 := by
    intro h
    rw [show z = -1 by linear_combination h,norm_neg,norm_one] at hz
    exact hz.false
  intro x hx
  have e := hh (3*x)
  rw [show 3*x/3 = x by ring] at e
  have h := he (3*x/2) (by positivity)
  rw [show 2*(3*x/2) = 3*x by ring] at h
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  linear_combination z * e + h

private theorem real_contradiction {H : ℝ → ℂ} (ha : Alive H) (hc : Continuous H)
    (he : Eigen H 2 z) (hz : 1 < ‖z‖) (hr : ∀ t, star (H t) = H t)
    (hh : ∀ t : ℝ, H t + H (t/2) + H (t/3) = 0) : False := by
  have ch := continuous_character hc ha ⟨_,he⟩ ⟨_,harmonic_eigen he hz hh⟩
  have hs (t : ℝ) (ht : 0 < t) : 0 < (H t * H 1).re := by
    have h := Real.sqrt_pos_of_pos ht
    have e := ch _ h _ h
    rw [Real.mul_self_sqrt ht.le] at e
    rw [e]
    have hm := congrArg Complex.im (hr (Real.sqrt t))
    have hi : (H (Real.sqrt t)).im = 0 := by
      simp only [Complex.star_def,Complex.conj_im] at hm
      linarith
    have hn : (H (Real.sqrt t)).re ≠ 0 := by
      intro h₀
      exact ch.ne ha h (Complex.ext h₀ hi)
    rw [Complex.mul_re,hi,zero_mul,sub_zero]
    exact mul_self_pos.mpr hn
  have h := congrArg Complex.re (congrArg (· * H 1) (hh 1))
  simp only [add_mul,Complex.add_re,zero_mul,Complex.zero_re] at h
  linarith [hs 1 one_pos,hs (1/2) (by norm_num),hs (1/3) (by norm_num)]

theorem no_binary_mode (hu : star u = u) (hl : localBound u)
    (hw : small 2 R (residual u)) (hn : ¬small 2 R u)
    (h : small 2 R (dilate 2 u - z • u)) : False := by
  have hz := real_mode hu hn h
  obtain ⟨r,D,hr,ha,H⟩ := mode_of_step (by decide) hl hn h
  have h₂ : Eigen H.profile 2 z := by
    intro x _
    simpa only [Nat.cast_ofNat] using H.scale_profile x
  have hreal (t : ℝ) : star (H.profile t) = H.profile t := by
    refine tendsto_nhds_unique ((H.tendsto t).star.congr ?_) (H.tendsto t)
    intro j
    have h' (n : ℕ) : star (u n) = u n := congrFun hu _
    simp only [view,star_div₀,star_pow,h',hz]
  exact real_contradiction (H.nontrivial ha hn) (H.continuous_profile hl) h₂ H.large hreal
    (H.harmonic hr hw)

def half (u : Seq) : Seq := fun n => u (n/2)

theorem independent_half (hu : star u = u) (hl : localBound u)
    (hw : small 2 R (residual u)) (hn : ¬small 2 R u)
    (h : small 2 R (a • u + b • half u)) : a = 0 ∧ b = 0 := by
  have hs : small 2 R (a • dilate 2 u + b • u) := by
    have eq : (fun n => (a • u + b • half u) (2*n)) = a • dilate 2 u + b • u := by
      ext1 n
      simp [dilate,half]
    exact eq ▸ h.shift
  by_cases ha : a = 0
  · rw [ha,zero_smul,zero_add] at hs
    exact ⟨ha,by by_contra hb; exact hn (hs.cancel hb)⟩
  exfalso
  apply no_binary_mode (z:=-b/a) hu hl hw hn
  have e : a⁻¹ • (a • dilate 2 u + b • u) = dilate 2 u - (-b/a) • u := by
    rw [smul_add,inv_smul_smul₀ ha,smul_smul,neg_div,neg_smul,sub_neg_eq_add,div_eq_inv_mul]
  rw [← e]
  exact hs.smul _

end
end DigitRank

import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Convolution

/-! Reflected finite filters. The equal-energy argument for binary products is due
to Filaseta. Here all translations and their adjoints act on integer-indexed rows. -/

noncomputable section

namespace Lighter

open Finset Function

def push (t : ℤ) (f : Row) : Row := fun j => f (j-t)

theorem push_push (s t : ℤ) (f : Row) : push s (push t f) = push (s+t) f := by
  funext i
  simp only [push, sub_add_eq_sub_sub]

theorem push_finite {f : Row} (h : HasFiniteSupport f) (t : ℤ) :
    HasFiniteSupport (push t f) :=
  HasFiniteSupport.comp_of_injective (Equiv.subRight t).injective h

def dot (f g : Row) := ∑ᶠ i, f i * g i

theorem dot_add {f g : Row} (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) (z : Row) :
    dot (f+g) z = dot f z + dot g z := by
  unfold dot
  simp only [Pi.add_apply, add_mul]
  exact finsum_add_distrib (hf.mul_left z) (hg.mul_left z)

theorem add_dot {f : Row} (hf : HasFiniteSupport f) (g z : Row) :
    dot f (g+z) = dot f g + dot f z := by
  unfold dot
  simp only [Pi.add_apply, mul_add]
  exact finsum_add_distrib (hf.mul_left g) (hf.mul_left z)

/-- A pair consists of a filter and its reflection about the indicated total degree.
The product clause uses reverse composition to expose the adjoint law directly. -/
inductive FilterPair : ℤ → (Row → Row) → (Row → Row) → Prop
  | shift (m t : ℤ) : FilterPair m (push t) (push (m-t))
  | scale (a : ℝ) : FilterPair 0 (fun f i => a*f i) (fun f i => a*f i)
  | join {m : ℤ} {A B C D : Row → Row} :
      FilterPair m A B → FilterPair m C D → FilterPair m (A+C) (B+D)
  | comp {m n : ℤ} {A B C D : Row → Row} :
      FilterPair m A B → FilterPair n C D →
      FilterPair (m+n) (A ∘ C) (D ∘ B)

namespace FilterPair

variable {m n : ℤ} {A B C D : Row → Row}

theorem symm (h : FilterPair m A B) : FilterPair m B A := by
  induction h with
  | shift m t => simpa using FilterPair.shift m (m-t)
  | scale a => exact .scale a
  | join _ _ ih ig => exact ih.join ig
  | comp _ _ ih ig => rw [add_comm]; exact ig.comp ih

theorem finite (h : FilterPair m A B) {f : Row} (hf : HasFiniteSupport f) :
    HasFiniteSupport (A f) := by
  induction h generalizing f with
  | shift => exact push_finite hf _
  | scale a => exact HasFiniteSupport.mul_right (fun _ => a) hf
  | join _ _ ih ig => exact (ih hf).add (ig hf)
  | comp _ _ ih ig => exact ih (ig hf)

theorem linear (h : FilterPair m A B) (f g : Row) : A (f+g) = A f + A g := by
  induction h generalizing f g with
  | shift => rfl
  | scale => ext i; exact mul_add _ _ _
  | join _ _ ih ig => simp only [Pi.add_apply,ih,ig]; abel
  | comp _ _ ih ig => simp only [Function.comp_apply,ig,ih]

theorem scalar (h : FilterPair m A B) (a : ℝ) (f : Row) :
    A (fun i => a*f i) = fun i => a*A f i := by
  induction h generalizing f with
  | shift => rfl
  | scale => ext i; exact mul_left_comm _ _ _
  | join _ _ ih ig => ext i; simp only [Pi.add_apply,ih,ig,mul_add]
  | comp _ _ ih ig => simp only [Function.comp_apply,ig,ih]

theorem translate (h : FilterPair m A B) (t : ℤ) (f : Row) :
    A (push t f) = push t (A f) := by
  induction h generalizing f with
  | shift => rw [push_push, push_push, add_comm]
  | scale => rfl
  | join _ _ ih ig => rw [Pi.add_apply, ih, ig]; rfl
  | comp _ _ ih ig => simp only [Function.comp_apply,ig,ih]

theorem commute (h : FilterPair m A B) (k : FilterPair n C D) (f : Row) :
    A (C f) = C (A f) := by
  induction k generalizing f with
  | shift => exact h.translate _ _
  | scale => exact h.scalar _ _
  | join _ _ ih ig => rw [Pi.add_apply, h.linear, ih, ig]; rfl
  | comp _ _ ih ig => simp only [Function.comp_apply,ig,ih]

theorem adjoint (h : FilterPair m A B) {f : Row} (hf : HasFiniteSupport f) (g : Row) :
    dot (A f) g = dot f (push (-m) (B g)) := by
  induction h generalizing f g with
  | shift m t =>
    rw [push_push]
    unfold dot
    refine finsum_eq_of_bijective (Equiv.subRight t) (Equiv.subRight t).bijective ?_
    intro x
    change f (x-t) * g x = f (x-t) * g (x-t-(-m+(m-t)))
    rw [show x-t-(-m+(m-t)) = x by omega]
  | scale =>
    apply finsum_congr
    intro i
    simp [push, mul_assoc, mul_left_comm]
  | join h k ih ig =>
    rw [Pi.add_apply, dot_add (h.finite hf) (k.finite hf), ih hf, ig hf,
      ← add_dot hf]
    rfl
  | @comp m n A B C D h k ih ig =>
    rw [Function.comp_apply, ih (k.finite hf), ig hf, k.symm.translate, push_push,
      show -n + -m = -(m+n) by omega]
    rfl

theorem energy (h : FilterPair m A B) {f : Row} (hf : HasFiniteSupport f) :
    dot (A f) (A f) = dot (B f) (B f) := by
  rw [h.adjoint hf, h.symm.adjoint hf, h.commute h.symm]

theorem mass (h : FilterPair m A B) {f : Row} (hf : HasFiniteSupport f) :
    dot (A f) 1 = dot (B f) 1 := by
  induction h generalizing f with
  | shift m t =>
    have eq (k : ℤ) : dot (push k f) 1 = dot f 1 := by
      exact finsum_eq_of_bijective (Equiv.subRight k) (Equiv.subRight k).bijective fun _ => rfl
    rw [eq,eq]
  | scale => rfl
  | join h k ih ig =>
    rw [Pi.add_apply, Pi.add_apply, dot_add (h.finite hf) (k.finite hf),
      dot_add (h.symm.finite hf) (k.symm.finite hf), ih hf, ig hf]
  | comp h k ih ig =>
    rw [Function.comp_apply, Function.comp_apply, ih (k.finite hf),
        h.symm.commute k, ig (h.symm.finite hf)]

theorem binary (h : FilterPair m A B) {f : Row} (hf : HasFiniteSupport f)
    (ha : ∀ i, Bit (A f i)) (hb : ∀ i, Whole (B f i)) (i : ℤ) : Bit (B f i) := by
  have hm := h.mass hf
  have he := h.energy hf
  have eq : dot (A f) (A f) = dot (A f) 1 := by
    apply finsum_congr
    intro j
    rcases ha j with h | h <;> simp [h]
  rw [eq, hm] at he
  let e : Row := fun j => B f j * B f j - B f j * 1
  have fin := h.symm.finite hf
  have he' : HasFiniteSupport e :=
    (fin.mul_left _).sub (fin.mul_left 1)
  have zero : ∑ᶠ j, e j = 0 := by
    exact (finsum_sub_distrib (fin.mul_left (B f)) (fin.mul_left 1)).trans
      (sub_eq_zero.mpr he.symm)
  let hfin : (support e).Finite := he'
  rw [finsum_eq_sum_of_support_subset e (show support e ⊆ ↑hfin.toFinset from
    fun _ h => (Set.Finite.mem_toFinset hfin).mpr h)] at zero
  have nn : ∀ j, 0 ≤ e j := fun j => by simpa [e] using (hb j).gap
  have ei : e i = 0 := by
    by_contra bad
    have hi : i ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr bad
    have := Finset.single_le_sum (f := e) (fun j _ => nn j) hi
    exact bad ((this.trans_eq zero).antisymm (nn i))
  simp only [e, mul_one, sub_eq_zero] at ei
  exact (mul_eq_zero.mp (show B f i * (B f i - 1) = 0 by rw [mul_sub,ei,mul_one,sub_self])).imp_right
    sub_eq_zero.mp

theorem zero (m : ℤ) : FilterPair m (fun _ _ => 0) (fun _ _ => 0) := by
  have h := (FilterPair.scale 0).comp (FilterPair.shift m 0)
  rw [zero_add] at h
  simp only [Function.comp_def, zero_mul] at h
  exact h

theorem sum {ι : Type*} (s : Finset ι) {A B : ι → Row → Row}
    (h : ∀ i ∈ s, FilterPair m (A i) (B i)) :
    FilterPair m (fun f j => ∑ i ∈ s, A i f j) (fun f j => ∑ i ∈ s, B i f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).join (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rolling (U : Finset ℤ) (m : ℤ) : FilterPair m (roll U) (roll (Mirror U m)) := by
  have h : roll (Mirror U m) = (fun f j => ∑ i ∈ U, f (j-(m-i))) := by
    funext f j
    exact mirror_sum U m (fun i => f (j-i))
  rw [h]
  exact sum (A := push) (B := fun i => push (m-i)) U (fun i _ => .shift m i)

theorem layers (U : Finset ℤ) (m : ℤ) (d : ℕ) :
    FilterPair (d*m) (layer U d) (layer (Mirror U m) d) := by
  induction d with
  | zero =>
    have h : push 0 = id := by funext f j; simp [push]
    rw [Nat.cast_zero, zero_mul]
    change FilterPair 0 id id
    simpa only [h, sub_zero] using FilterPair.shift 0 0
  | succ d ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    have hl : layer U (d+1) = roll U ∘ layer U d := funext (layer_succ U d)
    rw [hl]
    exact (rolling U m).comp ih

end FilterPair

def block (U : Finset ℤ) (t : ℤ) (d : ℕ) (e : ℕ → ℝ) (f : Row) : Row :=
  fun i => ∑ j ∈ range (d+1), e j * layer U (d-j) f (i-j*t)

theorem dual_block (U : Finset ℤ) (m t s : ℤ) (ht : t+s=m) (d : ℕ) (e : ℕ → ℝ) :
    FilterPair (d*m) (block U t d e) (block (Mirror U m) s d e) := by
  apply FilterPair.sum (A := fun j f i => e j * layer U (d-j) f (i-j*t))
    (B := fun j f i => e j * layer (Mirror U m) (d-j) f (i-j*s))
  intro j hj
  let a := (FilterPair.scale (e j)).comp (FilterPair.shift (j*m) (j*t))
  have h := a.comp (FilterPair.layers U m (d-j))
  have hj' : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [zero_add, Nat.cast_sub hj', show (j:ℤ)*m + (d-j)*m = d*m by ring,
    show (j:ℤ)*m - j*t = j*s by rw [← ht]; ring] at h
  have hb := (FilterPair.layers U m (d-j)).symm
  have step : layer (Mirror U m) (d-j) ∘ (push (j*s) ∘ (fun f i => e j * f i)) =
      (fun f i => e j * layer (Mirror U m) (d-j) f (i-j*s)) := by
    funext f i
    simp only [Function.comp_apply,hb.translate,hb.scalar]
    rfl
  rw [step] at h
  exact h

end Lighter

/-! The partner weights span a finite integral module stable under the exceptional
coefficient. Use the resulting integral relation and one rational coordinate map. -/

noncomputable section

namespace Lighter

open Finset Function Polynomial

namespace Game

theorem integral (G : Game) : IsIntegral ℤ (-G.a) := by
  let T := insert 0 (G.b '' (↑(Icc 0 G.B) : Set ℤ))
  have hT : T.Finite := ((Finset.finite_toSet _).image G.b).insert _
  let N := Submodule.span ℤ T
  have mem (i : ℤ) : G.b i ∈ N := by
    apply Submodule.subset_span
    by_cases h : 0 ≤ i ∧ i ≤ G.B
    · exact .inr ⟨i,mem_Icc.mpr h,rfl⟩
    · have hi : G.b i = 0 := by
        rcases le_or_gt 0 i with hi | hi
        · exact G.past _ (by omega)
        · exact G.zero _ hi
      exact .inl hi
  have one : (1:ℝ) ∈ N := G.start ▸ mem 0
  have base (i : ℤ) : -G.a * G.b i ∈ N := by
    have hc : G.C (i+G.t) ∈ N := by
      rcases G.bit (i+G.t) with e|e
      · rw [e]; exact N.zero_mem
      · rw [e]; exact one
    have hr : roll G.U G.b (i+G.t) ∈ N := N.sum_mem fun _ _ => mem _
    have e : -G.a * G.b i = roll G.U G.b (i+G.t) - G.C (i+G.t) := by
      rw [C, add_sub_cancel_right]; ring
    rw [e]
    exact N.sub_mem hr hc
  refine isIntegral_of_smul_mem_submodule (A := ℝ) N ?_ (Submodule.fg_span hT) (-G.a) ?_
  · intro hb
    rw [hb] at one
    simp at one
  · intro x hx
    change -G.a * x ∈ N
    refine Submodule.span_induction (s := T) (p := fun z _ => -G.a * z ∈ N) ?_ ?_ ?_ ?_ hx
    · rintro _ (rfl|⟨i,_,rfl⟩)
      · rw [mul_zero]; exact N.zero_mem
      · exact base i
    · rw [mul_zero]; exact N.zero_mem
    · intro x y _ _ a b
      rw [mul_add]; exact N.add_mem a b
    · intro z y _ h
      rw [mul_smul_comm]; exact N.smul_mem _ h

end Game

/-- Reversed coefficients of the minimal polynomial of -a, together with
a rational linear functional reading the coefficient of the highest basis power. -/
structure Law (a : ℝ) where
  d : ℕ
  big : 2 ≤ d
  e : ℕ → ℝ
  monic : e 0 = 1
  int : ∀ j, Whole (e j)
  last : e d ≠ 0
  root : ∑ j ∈ range (d+1), e j * (-a)^(d-j) = 0
  read : ℝ →ₗ[ℚ] ℝ
  peak : ∀ j < d, read ((-a)^j) = if j+1=d then 1 else 0

private theorem top_coordinate {x : ℝ} {d : ℕ} (hd : 0 < d)
    (hi : LinearIndependent ℚ (fun i : Fin d => x^(i:ℕ))) :
    ∃ L : ℝ →ₗ[ℚ] ℝ, ∀ j < d, L (x^j) = if j+1=d then 1 else 0 := by
  let v := fun i : Fin d => x^(i:ℕ)
  let f := Finsupp.linearCombination ℚ v
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr hi.finsuppLinearCombination_injective)
  let k : Fin d := ⟨d-1,by omega⟩
  refine ⟨(Algebra.linearMap ℚ ℝ).comp ((Finsupp.lapply k).comp g),?_⟩
  intro j hj
  let l : Fin d := ⟨j,hj⟩
  have h := DFunLike.congr_fun hg (Finsupp.single l 1)
  change g (Finsupp.linearCombination ℚ v (Finsupp.single l 1)) = _ at h
  rw [Finsupp.linearCombination_single, one_smul] at h
  change g (x^j) = Finsupp.single l 1 at h
  by_cases h' : j+1=d
  · have e : l = k := Fin.ext (by dsimp [k,l]; omega)
    simp [h, e, h']
  · have e : l ≠ k := fun w => by
      have h0 := congrArg Fin.val w
      dsimp [l,k] at h0
      omega
    simp [h, h', e]

theorem Game.law (G : Game) : Nonempty (Law G.a) := by
  let x := -G.a
  let p := minpoly ℤ x
  let d := p.natDegree
  let e := fun j => (p.coeff (d-j) : ℝ)
  have hx : IsIntegral ℤ x := G.integral
  have hd : 0 < d := minpoly.natDegree_pos hx
  have em : e 0 = 1 := by
    have hp : p.Monic := minpoly.monic hx
    simp [e,d,hp.coeff_natDegree]
  have ei (j) : Whole (e j) := ⟨_,rfl⟩
  have er : ∑ j ∈ range (d+1), e j * x^(d-j) = 0 := by
    have h := minpoly.aeval ℤ x
    rw [aeval_eq_sum_range] at h
    rw [← sum_range_reflect] at h
    simpa only [e,d,x,p,Nat.add_sub_cancel,zsmul_eq_mul] using h
  have big : 2 ≤ d := by
    by_contra! bad
    have eq : d = 1 := by omega
    rw [eq] at er
    norm_num [sum_range_succ, em] at er
    have aa : e 1 = G.a := by dsimp [x] at er; linarith
    have ha := ei 1
    rw [aa] at ha
    exact (ha.pos G.a0).not_gt G.a1
  have hmap : minpoly ℚ x = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hl : e d ≠ 0 := by
    have hz := minpoly.coeff_zero_ne_zero (hx.tower_top (A := ℚ))
      (show x ≠ 0 from neg_ne_zero.mpr G.a0.ne')
    rw [hmap,coeff_map] at hz
    simp only [e, tsub_self]
    intro z
    exact hz (by rw [show p.coeff 0 = 0 by exact_mod_cast z, map_zero])
  have hdeg : (minpoly ℚ x).natDegree = d := by
    rw [hmap]
    exact (show p.Monic from minpoly.monic hx).natDegree_map _
  have hi := linearIndependent_pow (K := ℚ) x
  rw [hdeg] at hi
  obtain ⟨L,hL⟩ := top_coordinate hd hi
  exact ⟨⟨d,big,e,em,ei,hl,er,L,hL⟩⟩

end Lighter

/-! Triangular coefficient coordinates. The underlying functional is the top
power coefficient as in Baravelli, applied directly to the finite partner.
The resulting rows agree with the coordinates of twinheterodox, equation (3). -/

noncomputable section

namespace Lighter

open Finset

namespace Law

variable {a : ℝ} (L : Law a)

def cut (j : ℕ) : ℝ →+ ℝ where
  toFun x := L.read ((-a)^(L.d-1-j) * x)
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

theorem cut_one (j : ℕ) (hj : j < L.d) :
    L.cut j 1 = if j = 0 then 1 else 0 := by
  change L.read (_ * 1) = _
  rw [mul_one, L.peak _ (by omega)]
  split <;> split <;> first |rfl| omega

theorem initial : L.cut 0 1 = 1 := L.cut_one 0 (by have := L.big; omega)

theorem cut_bit {x : ℝ} (h : Bit x) : L.cut 0 x = x := by
  rcases h with rfl|rfl
  · exact map_zero _
  · exact L.initial

theorem cut_empty {x : ℝ} (h : Bit x) {j : ℕ} (hj : j+1 < L.d) :
    L.cut (j+1) x = 0 := by
  rcases h with rfl|rfl
  · exact map_zero _
  · simp [L.cut_one _ hj]

theorem cut_step (x : ℝ) {j : ℕ} (hj : j+1 < L.d) :
    L.cut (j+1) (a*x) = -L.cut j x := by
  change L.read ((-a)^(L.d-1-(j+1))*(a*x)) = -L.read ((-a)^(L.d-1-j)*x)
  rw [← map_neg, show L.d-1-j=L.d-1-(j+1)+1 by omega, pow_succ]
  congr 1
  ring

/-- The first coordinate of multiplication by the exceptional weight. -/
def sig : ℝ →+ ℝ where
  toFun x := L.cut 0 (a*x)
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

theorem cut_weight (x : ℝ) : L.cut 0 (a*x) = L.sig x := rfl

theorem sig_formula (x : ℝ) :
    L.sig x = ∑ j ∈ range L.d, L.e (j+1) * L.cut j x := by
  have h := L.root
  rw [sum_range_succ', L.monic, one_mul, Nat.sub_zero] at h
  have hd := L.big
  change L.read ((-a)^(L.d-1-0)*(a*x)) = _
  rw [Nat.sub_zero, show (-a)^(L.d-1)*(a*x) =
      (∑ j ∈ range L.d, L.e (j+1) * (-a)^(L.d-(j+1))) * x by
        rw [show (∑ j ∈ range L.d, L.e (j+1) * (-a)^(L.d-(j+1))) = -(-a)^L.d
          by linarith, show (-a)^L.d = (-a)^(L.d-1)*(-a) from
            (by rw [← pow_succ, Nat.sub_add_cancel (by omega)])]
        ring, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = L.e (j+1) * L.read ((-a)^(L.d-1-j)*x)
  rw [show L.d-(j+1) = L.d-1-j by omega, mul_assoc]
  obtain ⟨z,hz⟩ := L.int (j+1)
  rw [hz, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem sig_one : L.sig 1 = L.e 1 := by
  rw [L.sig_formula, sum_eq_single_of_mem 0 (mem_range.mpr (by have := L.big; omega)),
      L.initial, mul_one]
  intro j hj hne
  simp [L.cut_one j (mem_range.mp hj), hne]

theorem cut_integral {x : ℝ} (h : Whole x) (j : ℕ) (hj : j < L.d) : Whole (L.cut j x) := by
  obtain ⟨n,rfl⟩ := h
  rw [show (n:ℝ) = n • (1:ℝ) by simp, map_zsmul, L.cut_one j hj]
  split
  · exact ⟨n,by simp⟩
  · exact ⟨0,by simp⟩

theorem cut_mul_integral {x : ℝ} (h : ∀ j < L.d, Whole (L.cut j x))
    (j : ℕ) (hj : j < L.d) : Whole (L.cut j (a*x)) := by
  cases j with
  | zero =>
    rw [L.cut_weight, L.sig_formula]
    exact Whole.sum fun k hk => (L.int _).mul (h _ (mem_range.mp hk))
  | succ j =>
    rw [L.cut_step x hj]
    simpa using (show Bit (0:ℝ) from .inl rfl).whole.sub (h j (by omega))

theorem cut_two (h : 2 < L.d) : L.cut 2 (a*a) = 1 := by
  rw [L.cut_step a h, show L.cut 1 a = -1 from by
    simpa [L.initial] using L.cut_step 1 (j := 0) (by omega), neg_neg]

include L

theorem not_whole : ¬ Whole a := by
  intro ha
  have h : 1 < L.d := L.big
  obtain ⟨z,hz⟩ := ha
  have q : L.cut 1 a = -1 := by
    simpa [L.initial] using L.cut_step 1 (j := 0) h
  have k := congrArg (L.cut 1) hz
  rw [q, show (z:ℝ) = z • (1:ℝ) by simp, map_zsmul, L.cut_one 1 h] at k
  norm_num at k

theorem not_twice : ¬ Whole (a+a) := by
  rintro ⟨z,hz⟩
  have h : 1 < L.d := L.big
  have q : L.cut 1 a = -1 := by
    simpa [L.initial] using L.cut_step 1 (j := 0) h
  have k := congrArg (L.cut 1) hz
  rw [map_add, q, show (z:ℝ) = z • (1:ℝ) by simp, map_zsmul, L.cut_one 1 h] at k
  norm_num at k

end Law

namespace Game

variable (G : Game) (L : Law G.a)

/-- Coordinate number j of the partner weights. -/
def P (j : ℕ) : Row := fun i => L.cut j (G.b i)

theorem P_head (i : ℤ) :
    roll G.U (G.P L 0) i = G.C i - L.sig (G.b (i-G.t)) := by
  have h := L.cut_bit (G.bit i)
  conv_lhs at h => rw [C, map_add, roll, map_sum, L.cut_weight]
  exact eq_sub_of_add_eq h

theorem P_succ {j : ℕ} (hj : j+1 < L.d) (i : ℤ) :
    roll G.U (G.P L (j+1)) i = G.P L j (i-G.t) := by
  have h := L.cut_empty (G.bit i) hj
  rw [C, map_add, roll, map_sum, L.cut_step _ hj, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem P_whole (i : ℤ) : ∀ j < L.d, Whole (G.P L j i) := by
  suffices ∀ n : ℕ, ∀ k : ℤ, k < n → ∀ j < L.d, Whole (L.cut j (G.b k)) from
    this (i+1).toNat i (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk j _
    rw [G.zero _ (by omega : k < 0), map_zero]
    exact ⟨0,by simp⟩
  | succ n ih =>
    intro k hk j hj
    have h := L.cut_integral (G.bit k).whole j hj
    rw [C, roll, ← add_sum_erase _ _ G.lo, sub_zero, map_add, map_add, map_sum] at h
    have w : Whole (∑ u ∈ G.U.erase 0, L.cut j (G.b (k-u))) := by
      refine Whole.sum fun u hu => ih _ ?_ _ hj
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      have := G.u0 hm
      omega
    have t := L.cut_mul_integral (ih (k-G.t) (by have := G.t0; omega)) j hj
    simpa using (h.sub t).sub w

theorem P_early {j : ℕ} (hj : j < L.d) (i : ℤ) (hi : i < j * G.t) : G.P L j i = 0 := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hi
    simp [P, G.zero i hi]
  | succ j ih =>
    suffices ∀ n : ℕ, ∀ k : ℤ, k < n → k < (↑(j+1:ℕ) : ℤ)*G.t →
        G.P L (j+1) k = 0 from this (i+1).toNat i (by omega) hi
    intro n
    induction n with
    | zero =>
      intro k hk _
      simp [P,G.zero k (by omega)]
    | succ n ih' =>
      intro k hk hkt
      have h := G.P_succ L hj k
      rw [roll_head G.lo] at h
      · exact h.trans (ih (by omega) _ (by push_cast at hkt; linarith))
      · intro u hu hne
        have := G.u0 hu
        exact ih' _ (by omega) (by omega)

end Game

end Lighter

/-! The two binary products arise from a common finite integral row. No division
of formal series is needed. The top coordinate, shifted back, gives the row itself. -/

noncomputable section

namespace Lighter

open Finset Function

namespace Game

variable (G : Game) (L : Law G.a)

def H (i : ℤ) := G.P L (L.d-1) (i+↑(L.d-1)*G.t)

def X (j : ℕ) := layer G.U (L.d-j) (G.H L)

theorem P_zero (j : ℕ) {i : ℤ} (h : G.b i = 0) : G.P L j i = 0 := by
  simp [P,h]

theorem P_bit {i : ℤ} (h : Bit (G.b i)) : G.P L 0 i = G.b i := L.cut_bit h

theorem H_floor (i : ℤ) (hi : i < 0) : G.H L i = 0 :=
  G.P_early L (by have := L.big; omega : L.d-1 < L.d) _ (by omega)

theorem H_whole (i : ℤ) : Whole (G.H L i) :=
  G.P_whole L _ _ (by have := L.big; omega)

theorem H_fin : HasFiniteSupport (G.H L) := by
  refine (Finset.finite_toSet (Icc 0 G.B)).subset ?_
  intro i hi
  have hi' : G.H L i ≠ 0 := hi
  refine mem_Icc.mpr ⟨le_of_not_gt fun h => hi' (G.H_floor L i h), ?_⟩
  have ht := mul_nonneg (Int.natCast_nonneg (L.d-1)) G.t0.le
  exact le_of_not_gt fun h => hi' (G.P_zero L _ (G.past _ (by omega)))

theorem layer_eq (h j : ℕ) (hd : j+1+h = L.d) (i : ℤ) :
    layer G.U h (G.H L) i = G.P L j (i+j*G.t) := by
  induction h generalizing i j with
  | zero =>
    rw [layer_zero,H,show L.d-1=j by omega]
  | succ h ih =>
    rw [layer_succ]
    have e := G.P_succ L (j := j) (by omega) (i + ↑(j+1:ℕ)*G.t)
    rw [show i + ↑(j+1:ℕ)*G.t - G.t = i+j*G.t by push_cast; ring] at e
    rw [← e, roll,roll]
    refine sum_congr rfl fun u _ => ?_
    rw [ih (j+1) (by omega), show i-u+↑(j+1:ℕ)*G.t = i+↑(j+1:ℕ)*G.t-u by omega]

theorem X_P {j : ℕ} (hj : j < L.d) (i : ℤ) :
    G.X L (j+1) i = G.P L j (i+j*G.t) := G.layer_eq L _ _ (by omega) _

theorem X_one : G.X L 1 = G.P L 0 := by
  ext i
  simpa using G.X_P L (j := 0) (by have := L.big; omega) i

theorem X_step {j : ℕ} (hj : j < L.d) : G.X L j = roll G.U (G.X L (j+1)) := by
  unfold X
  rw [show L.d-j=L.d-(j+1)+1 by omega, layer_succ]

theorem X_head (i : ℤ) : G.X L 0 i = G.C i - L.sig (G.b (i-G.t)) := by
  rw [G.X_step L (by have := L.big; omega : 0 < L.d),G.X_one, G.P_head]

theorem H_start : G.H L 0 = 1 := by
  have h := G.X_one L
  have e := congrFun h 0
  rw [X, layer_start G.lo (fun _ hu => G.u0 hu) (G.H_floor L), P, G.start,L.initial] at e
  exact e

theorem X_floor (j : ℕ) (i : ℤ) (hi : i < 0) : G.X L j i = 0 :=
  layer_floor (fun _ hu => G.u0 hu) (G.H_floor L) _ _ hi

theorem X_start (j : ℕ) : G.X L j 0 = 1 :=
  (layer_start G.lo (fun _ hu => G.u0 hu) (G.H_floor L) _).trans (G.H_start L)

theorem X_whole (j : ℕ) (i : ℤ) : Whole (G.X L j i) :=
  layer_int (G.H_whole L) _ _ _

theorem X_vanish {j : ℕ} (hj : j < L.d) {i : ℤ} (h : G.b (i+j*G.t) = 0) :
    G.X L (j+1) i = 0 := by rw [G.X_P L hj, G.P_zero L j h]

theorem active {j : ℕ} (hj : j < L.d) : 0 < G.b (j*G.t) := by
  refine (G.nn _).lt_of_ne fun e => ?_
  have h := G.X_vanish L hj (i := 0) (by rw [zero_add]; exact e.symm)
  rw [G.X_start] at h
  exact one_ne_zero h

theorem C_norm : G.C = block G.U G.t L.d L.e (G.H L) := by
  funext i
  rw [block, sum_range_succ', L.monic, one_mul, Nat.cast_zero, zero_mul, sub_zero]
  change G.C i = _ + G.X L 0 i
  rw [G.X_head, L.sig_formula, ← add_sub_assoc, add_sub_right_comm]
  suffices (∑ j ∈ range L.d,
         L.e (j+1) * layer G.U (L.d-(j+1)) (G.H L) (i-↑(j+1:ℕ)*G.t)) =
      ∑ j ∈ range L.d, L.e (j+1) * L.cut j (G.b (i-G.t)) by rw [this]; ring
  refine sum_congr rfl fun j hj => ?_
  change L.e (j+1) * G.X L (j+1) _ = _
  rw [G.X_P L (mem_range.mp hj),
    show i-↑(j+1:ℕ)*G.t + j*G.t=i-G.t by push_cast; ring]
  rfl

theorem mirrored (i : ℤ) : Bit (block (Mirror G.U G.m) G.s L.d L.e (G.H L) i) := by
  apply (dual_block G.U _ _ _ G.sum_eq L.d L.e).binary (G.H_fin L)
  · rw [← G.C_norm]
    exact G.bit
  · exact fun _ => Whole.sum fun j _ => (L.int j).mul (layer_int (G.H_whole L) _ _ _)

end Game

end Lighter

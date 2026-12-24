import Conjectures.Goldbach.DswStepGammaProgression.ProbeMass

/- Ends -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma full_cancel (hg : g.Monic) (ha : IsCoprime a g) (hn : 1 ≤ n) :
    (∑ i ∈ range (n+1), (prog n i g a:ℂ)) = 0 := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  apply mul_left_cancel₀ (show (phi g : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (phi_pos hg).ne')
  rw [mul_zero,mul_sum]
  simp_rw [← invert hg ha]
  rw [sum_comm]
  apply sum_eq_zero
  intro χ _
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  have h (i) (hi : i ∈ range (n+1)) : tw χ n i = mob χ (n-i)*charCoeff χ i :=
    (tw_eq χ (Nat.le_of_lt_succ (mem_range.mp hi))).trans (mul_comm _ _)
  rw [sum_congr rfl h,← sum_range_reflect]
  have he := convolution χ n
  rw [ite_eq_right (by omega : n ≠ 0)] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-1-i = n-i by omega,show n-(n-i)=i by omega]

lemma large_prog (hg : g.Monic) (ha : IsCoprime a g) (hd : g.natDegree ≤ d) (hn : d ≤ n) :
    (prog n d g a:ℂ) = (Fintype.card K:ℂ)^(d-g.natDegree) * mob (g:=g) 1 (n-d) := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  apply mul_left_cancel₀ (show (phi g : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (phi_pos hg).ne')
  rw [← invert hg ha,sum_eq_single_of_mem 1 (mem_univ _)]
  · have hu : IsUnit (Ring.inverse (AdjoinRoot.mk g a)) :=
      isUnit_iff_exists_inv.mpr ⟨_,Ring.inverse_mul_cancel _ (mk_unit_iff.mpr ha)⟩
    rw [phase,MulChar.one_apply hu,one_mul,tw_eq _ hn,← L,stable hg hd]
    ring
  intro χ _ hχ
  rw [tw_eq _ hn,coeff_vanish hg hχ hd,zero_mul,mul_zero]

def correction (g : K[X]) (s : ℕ) :=
  ∑ i ∈ range (s+1), (Fintype.card K:ℂ)^i * mob (g:=g) 1 (s-i)

theorem head (hg : g.Monic) (he : g.natDegree = m) (ha : IsCoprime a g) (hm : 1 ≤ m) (s : ℕ) :
    (∑ i ∈ range m, (prog (m+s) i g a:ℂ)) = -correction g s := by
  have h := full_cancel (n:=m+s) hg ha (by omega)
  rw [Nat.add_assoc,sum_range_add] at h
  rw [eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ h
  unfold correction
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  rw [large_prog hg ha (by omega) (by omega),he,Nat.add_sub_cancel_left,Nat.add_sub_add_left]

lemma correction_succ (g : K[X]) (s : ℕ) :
    correction g (s+1) = mob (g:=g) 1 (s+1) + Fintype.card K * correction g s := by
  rw [correction,correction,sum_range_succ',add_comm,Nat.sub_zero,pow_zero,one_mul,mul_sum]
  simp only [pow_succ',mul_assoc,Nat.add_sub_add_right]

lemma correction_series (hg : g.Monic) : ∃ f : PowerSeries ℂ,
    f*(poly g : PowerSeries ℂ) = 1 ∧
    (∀ s, correction g s = PowerSeries.coeff s f) ∧
      ∀ s, ‖correction g s‖ ≤ Nat.multichoose g.natDegree s := by
  obtain ⟨f,hf,hh⟩ := smooth hg
  have hc (s) : correction g s = PowerSeries.coeff s f := by
    induction s with
    | zero =>
      have he := congrArg (PowerSeries.coeff 0) hf
      simp [eulerFactor,Polynomial.coe_sub,Polynomial.coe_mul,mul_sub,← mul_assoc] at he
      simpa [correction]
    | succ n ih =>
      have he := congrArg (PowerSeries.coeff (n+1)) hf
      rw [PowerSeries.coeff_mk,factor_step] at he
      rw [correction_succ,he,ih]
      ring
  refine ⟨f,?_,hc,fun s => by rw [hc];exact hh _⟩
  rw [formal hg,mul_left_comm,← hf,mul_comm]
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk,L,convolution]
end Principal
end GammaProg
end
end

/- SplitPrincipal -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

open GammaProg.Word

def Linear (g : K[X]) (m : ℕ) := ∃ c : Fin m → K, Function.Injective c ∧ g = rootPoly c

omit [Fintype K] [DecidableEq K] in
lemma Linear.monic (hg : Linear g m) : g.Monic := by
  obtain ⟨c,_,rfl⟩ := hg
  exact rootPoly_monic c

omit [Fintype K] [DecidableEq K] in
lemma Linear.degree (hg : Linear g m) : g.natDegree = m := by
  obtain ⟨c,_,rfl⟩ := hg
  rw [rootPoly_degree,Fintype.card_fin]

lemma Linear.shift (hg : Linear g m) {E : Type} [Field E] [Fintype E] [Algebra K E]
    [Module.Finite K E] (he : Module.finrank K E = n) :
    psi (g := g) 1 n - (Fintype.card K : ℂ)^n = -(m:ℂ) := by
  obtain ⟨c,hc,rfl⟩ := hg
  let A := univ.image ((algebraMap K E) ∘ c)
  have hs : A.card = m := by
    unfold A
    rw [card_image_of_injective _ ((algebraMap K E).injective.comp hc),
      card_univ,Fintype.card_fin]
  have hz (x : E) : x ∈ A ↔ aeval x (rootPoly c) = 0 := by
    simp only [A,Function.comp_apply,mem_image,mem_univ,true_and,rootPoly,map_prod,map_sub,aeval_X,aeval_C]
    rw [prod_eq_zero_iff]
    simp only [mem_univ,true_and,sub_eq_zero]
    exact exists_congr fun _ => eq_comm
  have hq : (Fintype.card K : ℂ)^n = ∑ _x : E, (1:ℂ) := by
    symm
    rw [sum_const,nsmul_eq_mul,card_univ,Module.card_eq_pow_finrank (K:=K),he,
      Nat.cast_pow,mul_one]
  rw [psi_orbit _ he,hq,← sum_sub_distrib]
  rw [← sum_subset (subset_univ A) (fun x _ hx =>
    sub_eq_zero.mpr (one_nonroot (mt (hz x).mpr hx)))]
  rw [sum_congr rfl (g:=fun _ => (-1:ℂ)) (by
    intro x hx
    have hu : ¬ IsUnit (AdjoinRoot.mk (rootPoly c) (orbitPoly K x)) := by
      intro h
      obtain ⟨u,v,hg⟩ := mk_unit_iff.mp h
      apply_fun (aeval x) at hg
      simp only [map_add,map_mul,orbit_zero,(hz x).mp hx,mul_zero,add_zero,map_one] at hg
      exact zero_ne_one hg
    rw [MulChar.map_nonunit _ hu,zero_sub]),sum_const,nsmul_eq_mul,hs,mul_neg_one]

theorem Linear.exact (hg : Linear g m) (hn : 1 ≤ n) :
    psi (g := g) 1 n - (Fintype.card K : ℂ)^n = -(m:ℂ) := by
  obtain ⟨p, hchar, b, hp, hq⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension K p n
  let _ := Fintype.ofFinite E
  exact hg.shift (E:=E) (FiniteField.finrank_extension K p n)

variable {L : Type} [Field L] [Fintype L] [DecidableEq L] {g' : L[X]}

lemma Linear.poly_eq (hg : Linear g m) (hg' : Linear g' m) : poly g = poly g' := by
  ext n
  rw [poly_coeff hg.monic,poly_coeff hg'.monic]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [u_zero,u_zero]
    | succ n =>
      apply mul_left_cancel₀ (show ((n+1:ℕ):ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [← shifted_newton,← shifted_newton]
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi,_⟩ := mem_Icc.mp hi
      rw [hg.exact hi,hg'.exact hi,ih _ (by omega)]

lemma Linear.correction_eq (hg : Linear g m) (hg' : Linear g' m) (s : ℕ) :
    correction g s = correction g' s := by
  obtain ⟨f,hf,h,_⟩ := correction_series hg.monic
  obtain ⟨f',hf',h',_⟩ := correction_series hg'.monic
  rw [hg.poly_eq hg'] at hf
  have he : f = f' := by
    calc
      f = f * (f' * (poly g' : PowerSeries ℂ)) := by rw [hf',mul_one]
      _ = f' := by rw [mul_left_comm,hf,mul_one]
  rw [h,h',he]
end Principal
end GammaProg
end
end

/- ReadProbe -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j i : ℕ} [Fact p.Prime] [NeZero b]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GammaProg.Principal (correction)

theorem Regular.read (h : Regular b π α β) (n : ℕ) :
    ∃ g ∈ mon (F:=FExt p b 1) m, (π = 1 → Principal.Linear g m) ∧
      ∃ a, IsCoprime a g ∧ ∀ d ≤ n, (measured b n d π α β : ℂ) =
        (twist π : ℂ) * (-1:ℂ)^d * (prog n d g a : ℂ) := by
  obtain ⟨g,hg,hs,hr,a,ha,hv⟩ := h.polys (base p b) (base_card p b) n
  have hn (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, α j = z := by
    rw [hr,rootPoly_roots,bag,Multiset.mem_map]
    simp
  refine ⟨g,hg,?_,a,ha,?_⟩
  · intro hπ
    subst π
    have hx (i : Fin m) : α i ∈ Set.range (base p b) := by
      apply (fixed_bar (base p b) (base_card p b) _).mp
      rw [iterateFrobenius_def]
      exact (h.roots i).symm
    choose c hc using hx
    refine ⟨c,fun i j hij => h.distinct (by rw [← hc,← hc,hij]),?_⟩
    apply Polynomial.map_injective (base p b) (base p b).injective
    rw [hr,rootPoly,rootPoly,Polynomial.map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub,map_X,map_C,hc]
  intro d hd
  have he : measured b n d π α β = twist π * (-1:ℤ)^d * signedClass n d g a := by
    conv_lhs => rw [← hv,measured_eq (base p b) (base_card p b) hd hs _ _ _ hn]
  rw [he,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    ← actual hd g a,Complex.ofReal_intCast]

theorem single_error (h : Regular b τ x y) (s : ℕ) :
    ∃ g ∈ mon (F:=FExt p b 1) (t+1), (τ = 1 → Principal.Linear g (t+1)) ∧
    (signal b (t+1+s) t τ x y 1:ℂ) - (probe b (t+1+s) t τ x y 1:ℂ) =
      ((Perm.sign τ:ℤ):ℂ) * correction g s := by
  obtain ⟨g,hg,hu,a,ha,he⟩ := h.read (t+1+s)
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hg
  have hx := Principal.head hm hd ha (by omega) s
  rw [sum_range_succ] at hx
  refine ⟨g,hg,hu,?_⟩
  have hu' : (∑ i ∈ range t, (-1:ℂ)^i * (signal b (t+1+s) i τ x y 1:ℂ)) =
      (twist τ:ℂ) * ∑ i ∈ range t, (prog (t+1+s) i g a:ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [signal_one,he i (by have := mem_range.mp hi; omega)]
    have hc : (-1:ℂ)^i * (-1:ℂ)^i = 1 := by rw [← mul_pow]; simp
    linear_combination (twist τ:ℂ) * (prog (t+1+s) i g a:ℂ) * hc
  rw [probe_eq,crown,signal_one,he t (by omega)]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum]
  rw [hu',twist,Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_succ]
  have hc : (-1:ℂ)^t * (-1:ℂ)^t = 1 := by rw [← mul_pow]; simp
  linear_combination -((Perm.sign τ:ℤ):ℂ) * hx - ((Perm.sign τ:ℤ):ℂ) *
    ((prog (t+1+s) t g a:ℂ) + ∑ i ∈ range t, (prog (t+1+s) i g a:ℂ)) * hc
end Labels
end GammaProg
end
end

/- Constant -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j i : ℕ} [Fact p.Prime] [NeZero b]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GammaProg.Principal (correction)

open GammaProg.Pins GammaProg.Freq

omit [NeZero b] in
lemma split_power (h : Regular b 1 α β) (j : ℕ) [NeZero j] : Regular (b*j) 1 α β := by
  simpa only [one_pow] using h.power j

lemma probe_power (j : ℕ) [NeZero j] :
    probe (b*j) n d (τ^j) x y 1 = probe b n d τ x y j := by
  by_cases he : d = t <;> simp only [probe,he,ite_true,ite_false,crown,signal_power,mul_one]

lemma abs_int {z : ℤ} {c : ℂ} {r : ℕ} (he : (z:ℂ) = c) (hc : ‖c‖ ≤ r) :
    z.natAbs ≤ r := by
  rw [← he,Complex.norm_intCast] at hc
  have hv : |z| ≤ (r:ℤ) := by exact_mod_cast hc
  rw [← Int.natCast_natAbs] at hv
  exact_mod_cast hv

open GammaProg.Principal (Linear)

lemma correction_bound {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}
    (hg : g ∈ mon m) (s : ℕ) : ‖correction g s‖ ≤ Nat.multichoose m s := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hg
  obtain ⟨_,_,_,h⟩ := Principal.correction_series hm
  rw [← hd]
  exact h s

lemma probe_distance (h : Regular b τ x y) (s : ℕ) :
    |(signal b (t+1+s) t τ x y 1:ℝ) - (probe b (t+1+s) t τ x y 1:ℝ)| ≤
      ((t+s).choose s:ℝ) := by
  obtain ⟨g,hg,_,he⟩ := single_error h s
  have hu : ‖((Perm.sign τ:ℤ):ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with hs|hs <;> simp [hs]
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_intCast,
    Complex.ofReal_intCast,he,norm_mul,hu,one_mul]
  simpa only [Nat.multichoose_eq,show t+1+s-1 = t+s by omega] using correction_bound hg s

lemma probe_constant (h : Regular b 1 x y) (s : ℕ) :
    ∃ z : ℤ, z.natAbs ≤ (t+s).choose s ∧
      ∀ j, 1 ≤ j →
        signal b (t+1+s) t 1 x y j = probe b (t+1+s) t 1 x y j + z := by
  let f (j : ℕ) := signal b (t+1+s) t 1 x y j - probe b (t+1+s) t 1 x y j
  obtain ⟨g,hg,hu,he⟩ := single_error h s
  have h1 : (f 1:ℂ) = correction g s := by
    simpa only [f,Int.cast_sub,map_one,Units.val_one,Int.cast_one,one_mul] using he
  refine ⟨f 1,abs_int h1 (by
    simpa only [Nat.multichoose_eq,show t+1+s-1 = t+s by omega] using correction_bound hg s),?_⟩
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  obtain ⟨g',_,hu',he'⟩ := single_error (split_power h j) s
  have hs : signal (b*j) (t+1+s) t 1 x y 1 = signal b (t+1+s) t 1 x y j := by
    simpa only [one_pow,mul_one] using
      (signal_power (b:=b) (n:=t+1+s) (d:=t) (j:=j) (π:=1) (α:=x) (β:=y) 1)
  have hp : probe (b*j) (t+1+s) t 1 x y 1 = probe b (t+1+s) t 1 x y j := by
    simpa only [one_pow] using
      (probe_power (b:=b) (n:=t+1+s) (d:=t) (τ:=1) (x:=x) (y:=y) j)
  rw [add_comm _ (f 1),← sub_eq_iff_eq_add]
  apply Int.cast_injective (α:=ℂ)
  rw [h1,← hs,← hp,Int.cast_sub,he',(hu' rfl).correction_eq (hu rfl)]
  simp
end Labels
end GammaProg
end
end

/- Bottom -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j i : ℕ} [Fact p.Prime] [NeZero b]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GammaProg.Principal (correction)

open GammaProg.Pins GammaProg.Freq

variable {k : ℕ}
lemma equal_mob {K : Type} [Field K] [Fintype K] [DecidableEq K] {g g' : K[X]}
    (hg : Principal.Linear g m) (hu : Principal.Linear g' m) (k : ℕ) :
    mob (g:=g) 1 k = mob (g:=g') 1 k := by
  cases k with
  | zero =>
    simpa [correction] using hg.correction_eq hu 0
  | succ k =>
    have h := hg.correction_eq hu (k+1)
    rw [Principal.correction_succ,Principal.correction_succ,hg.correction_eq hu] at h
    exact add_right_cancel h

lemma full_row (ha : Regular b 1 α β) {g : (FExt p b 1)[X]}
    (hg : Principal.Linear g m) (k : ℕ) :
    (measured b (k+m) m 1 α β:ℂ) = mob (g:=g) 1 k := by
  obtain ⟨g',hg',hu,a,hc,he⟩ := ha.read (k+m)
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hg'
  have hx := he m (by omega)
  rw [twist,map_one,Units.val_one,mul_one,Fintype.card_fin,Int.cast_pow,Int.cast_neg,
    Int.cast_one,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
    Principal.large_prog hm hc hd.le (by omega),hd,Nat.sub_self,pow_zero,one_mul,
    Nat.add_sub_cancel] at hx
  exact hx.trans (equal_mob (hu rfl) hg k)

def bottomLine (b k : ℕ) [NeZero b] (x y : Fin (t+1) → Bar p) (j : ℕ) :=
  ∑ i ∈ range (k+1), (((p^b:ℕ):ℤ)^i)^j *
    signal b (k-i+t) t 1 (tail x) (advanced x y i) j

theorem bottom_value (h : Regular b 1 x y) (k j : ℕ) [NeZero j] :
    ∃ g : (FExt p (b*j) 1)[X], Principal.Linear g t ∧
      (bottomLine b k x y j:ℂ) = correction g k := by
  obtain ⟨g,_,hg,_⟩ := (split_power (regular_tail h) j).read k
  refine ⟨g,hg rfl,?_⟩
  rw [bottomLine,Int.cast_sum,correction,base_card]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,signal_pos,one_pow,full_row (split_power (advance_regular h i) j) (hg rfl)]
  rw [Int.cast_pow,Int.cast_pow,Int.cast_natCast,Nat.cast_pow,Nat.cast_pow,
    ← pow_mul,← pow_mul,← pow_mul,show b*(i*j)=b*j*i by ring]

theorem bottom_fixed (h : Regular b 1 x y) (k : ℕ) :
    ∃ z : ℤ, z.natAbs ≤ Nat.multichoose t k ∧
      ∀ j, 1 ≤ j → bottomLine b k x y j = z := by
  obtain ⟨g,hg,he⟩ := bottom_value h k 1
  refine ⟨_,abs_int he (correction_bound (mem_mon_iff.mpr ⟨hg.monic,hg.degree⟩) k),?_⟩
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  obtain ⟨u,hu,he'⟩ := bottom_value h k j
  apply Int.cast_injective (α:=ℂ)
  rw [he,he',hg.correction_eq hu]

omit [NeZero b] in
lemma constant_sheet (p : ℕ) [Fact p.Prime] (R : ℝ) {T : ℕ → ℤ} {m : ℕ}
    (h : ∃ z : ℤ, z.natAbs ≤ m ∧ ∀ j, 1 ≤ j → T j = z) :
    Sheet p R T m := by
  obtain ⟨z,hz,he⟩ := h
  have hd : PowerData T ({1}:Finset ℂ_[p]) (fun _ => z.toNat) (fun _ => (-z).toNat) := by
    refine ⟨by simp,fun _ => by dsimp only;omega,?_⟩
    intro j hj
    rw [he j hj,sums,sums,sum_singleton,sum_singleton,one_pow,mul_one,mul_one]
    have hx : z = ↑z.toNat - ↑(-z).toNat := by omega
    exact_mod_cast hx
  exact hd.sheet R (by rw [sum_singleton]; omega)
end Labels
end GammaProg
end
end

/- TopTier -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

variable {W w : ℕ}

lemma score_credit (t s : ℕ) : score (t+1) t s + (t+s).choose s = row (t+1) t s := by
  rw [score,ite_eq_left rfl,Nat.add_sub_cancel]
  apply Nat.sub_add_cancel
  rw [row,ite_eq_left (by omega : t < t+1),Nat.add_sub_cancel,P]
  refine le_trans ?_ (single_le_sum (f:=fun j => (t-j).choose (t-j) *
    (2*(t+1)-2-j+s).choose s) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self t)))
  rw [Nat.choose_self,one_mul,show 2*(t+1)-2-t=t by omega]

lemma credit (hw : 0 < w) (hw' : w ≤ W) (e s : ℕ) :
    W * e / w + s ≤ W * (e + s) / w := by
  rw [Nat.le_div_iff_mul_le hw,add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (by rw [mul_comm];gcongr)

lemma cover (hw : 0 < w) (hw' : w ≤ W) (h : Regular b 1 x y) (hd : d ≤ t)
    (hc : Sheet p (GpFruit.radius p s ^ b) (probe b (t+1+s) d 1 x y)
      (W * score (t+1) d s / w)) :
    Sheet p (GpFruit.radius p s ^ b) (signal b (t+1+s) d 1 x y)
      (W * row (t+1) d s / w) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    obtain ⟨z,hz,he⟩ := probe_constant h s
    have h1 := constant_sheet p (GpFruit.radius p s ^ b)
      (T:=fun _ => z) ⟨z,hz,fun _ _ => rfl⟩
    rw [← score_credit]
    exact ((hc.add h1).mono (credit hw hw' _ _)).congr fun j hj => (he j hj).symm
  rw [probe_lt hd] at hc
  exact hc.mono (Nat.div_le_div_right (Nat.mul_le_mul_left W (score_le _ _ _)))

theorem extended_tier (hp : 2 ≤ p) (hd : d < t) :
    Tier p b t s d (11*(s+3)) (s+13) := by
  intro e he u hu α β h
  cases t with
  | zero => omega
  | succ t =>
    apply cover (by omega) (by omega) h (by omega)
    by_cases ht : 1 ≤ t
    · obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht (by omega : e ≤ t) u
      exact hr.sheet _ (higher_rank (probe_rank hp h ht (by omega) hr) hu)
    have ht0 : t = 0 := by omega
    have he0 : e = 0 := by omega
    subst t e
    apply ((Sheet.zero p _).mono (Nat.zero_le _)).congr
    intro j _
    simp [probe,crown]

lemma top_count (ht : 1 ≤ t) (s : ℕ) :
    Nat.multichoose t (s+1) + ∑ i ∈ range (s+2), due t s (t-1) (i+1) =
    t.choose t * Small.B t s := by
  have h := packet_count ht (le_refl t) s
  have hz (u) : row t t u = 0 := by simp [row]
  simp only [hz,zero_add,Ranks.bottom] at h
  rw [← h,add_comm (∑ _ ∈ _,_),Nat.multichoose_eq,show t+(s+1)-1=t-1+(s+1) by omega]
  apply congrArg
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  cases t with
  | zero => omega
  | succ t =>
    by_cases he : i = 0
    · subst i
      simp [due,prior]
    rw [show s+2-1-i+1=s+2-i by omega,due,ite_eq_left (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [prior,Nat.add_sub_cancel,show s+1-(s+2-(j+1))=j by omega]

lemma Tier.edge_packet (hw : 0 < w) (hw' : w ≤ W)
    (h : Tier p b t s (t-1) W w) (ha : Regular b 1 x y) (ht : 1 ≤ t) :
    Sheet p (GpFruit.radius p s ^ b) (packet b (s+1) t x y)
      (W * (t.choose t * Small.B t s) / w) := by
  let R := GpFruit.radius p s ^ b
  let f (i j : ℕ) := (((p^b:ℕ):ℤ)^(i+1))^j *
      signal b (s+1-i+(t-1)) (t-1) 1 (tail x) (advanced x y (i+1)) j
  have hf (i : ℕ) (hi : i ∈ range (s+2)) : Sheet p R (f i) (W * due t s (t-1) (i+1) / w) := by
    have hil := mem_range.mp hi
    exact h.single (advance_regular ha (i+1)) le_rfl (Nat.le_add_left _ _) (by omega)
  have hc := constant_sheet p R (bottom_fixed ha (s+1))
  apply ((hc.add (Sheet.sum _ hf)).mono ?_).congr
  · intro j _
    simp only [packet,bottomLine,ite_eq_right (by omega : t ≠ 0),sum_add_distrib,f]
  rw [← top_count ht,Nat.le_div_iff_mul_le hw,add_mul,mul_add,sum_mul,mul_sum]
  exact Nat.add_le_add (by rw [mul_comm];gcongr)
    (sum_le_sum (fun i _ => Nat.div_mul_le_self _ _))

lemma Tier.full_packet (hw : 0 < w) (hw' : w ≤ W)
    (h : Tier p b t s (min d (t-1)) W w) (ha : Regular b 1 x y) (ht : 1 ≤ t)
    (hd : d ≤ t) (hk : k+d = t+1+s) :
    Sheet p (GpFruit.radius p s ^ b) (packet b k d x y)
      (W * (t.choose d * Small.B t s) / w) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    rw [min_eq_right (by omega)] at h
    rw [show k = s+1 by omega]
    exact h.edge_packet hw hw' ha ht
  rw [min_eq_left (by omega)] at h
  exact h.packet_bound hw ha hd hk
end Labels
end GammaProg
end
end

/- Uniform -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]

variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
variable (hD : τ^D = 1)

include hp ht h hD in
theorem negative_probe {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {N : ℕ}
    (hd : d ≤ t) (hn : t+1 ≤ n) (hd₀ : PowerData (probe b n d τ x y) r a c)
    (hs : Sheet p (GpFruit.radius p (n-(t+1)) ^ (b*D)) (packet (b*D) (n-d) d x y) N)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ N := by
  obtain ⟨hq,h0⟩ := norm_power p (b*D)
  obtain ⟨f,hf,hv⟩ := hs.walk (differ (n:=n) (d:=d) hp ht h hD (by omega)) hq h0
  have he : ‖ι ((p:ℂ_[p])^(b*D))‖ = ((p^b:ℕ):ℝ)^D := by
    rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast,Nat.cast_pow,pow_mul]
  have h1 : 1 ≤ ‖ι ((p:ℂ_[p])^(b*D))‖ := by
    rw [he]
    exact one_le_pow₀ (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hg : Orbit.Growth (Real.sqrt (p^b:ℕ)) (n-(t+1)) (probe b n d τ x y) := by
    simpa only [Nat.add_sub_of_le hn] using growth_probe h (by simpa only [Fintype.card_fin] using ht) hd (n-(t+1))
  refine hf.through hd₀ hg (fun σ => by rw [map_pow,map_natCast]) he h1 h0 ?_ hu hr
  intro w hw v hv' hu'
  exact (hv w hw.ne hw).mono fun k hk =>
    (low_minus_ext hp ht h hD hd hn w hw v hu' hd₀ hv').trans hk

variable {W w : ℕ}

include hp ht h hD in
theorem negative_tier
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd : d ≤ t) (hn : n = t+1+s)
    (hd₀ : PowerData (probe b n d τ x y) r a c)
    (hw : 0 < w) (hw' : w ≤ W) (hrank : Tier p (b*D) t s (min d (t-1)) W w)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ W * (t.choose d * Small.B t s) / w := by
  have ha := h.power D
  rw [hD] at ha
  apply negative_probe hp ht h hD hd (by omega) hd₀ _ ι hu hr
  rw [show n - (t+1) = s by omega]
  exact hrank.full_packet hw hw' ha (by simpa only [Fintype.card_fin] using ht) hd (by omega)

end Labels
end GammaProg
end
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

theorem negative_general (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (ht : 1 ≤ t) (hd : d ≤ t)
    (hd₀ : PowerData (probe b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ 11*(s+3)*(t.choose d * Small.B t s) / (s+13) := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩

  exact negative_tier hp (by simpa) h (pow_orderOf_eq_one τ) hd rfl hd₀
    (by omega) (by omega) (extended_tier hp (by omega)) ι hu hr

def adjusted (q : ℝ) (t d s : ℕ) :=
  let first := 11*(s+2)*score (t+1) d s / (s+12)
  let second := 11*(s+3)*(t.choose d * Small.B t s) / (s+13)
  (first:ℝ) * Real.sqrt q^(s+1) + (second:ℝ) * (10/9 * Real.sqrt q^(s+1))

theorem adjusted_bound (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(probe b (t+1+s) d τ x y 1 : ℝ)| ≤ adjusted (p^b:ℕ) t d s := by
  obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht hd s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := growth_probe h ht hd s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 11*(s+2)*score (t+1) d s / (s+12) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact probe_rank hp h ht hd hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (11*(s+3)*(t.choose d * Small.B t s) / (s+13)) := by
    intro u hu R hR
    exact negative_general hp h ht hd hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.bound hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs (s+1)).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => hr.poles ι hs hg hz (.inl ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)


lemma general_mass (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced (p^b:ℕ) t d s := by
  have hh := adjusted_bound hp h ht hd s hq
  rw [← signal_one]
  rcases hd.eq_or_lt with hd|hd
  · subst d
    have hx := abs_sub_le (signal b (t+1+s) t τ x y 1:ℝ) (probe b (t+1+s) t τ x y 1:ℝ) 0
    simp only [sub_zero] at hx
    refine hx.trans ?_
    refine le_trans (add_le_add (probe_distance h s) hh) ?_
    have hq₀ : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr (by linarith)
    have h1 := credit (W:=11*(s+2)) (w:=s+12) (by omega) (by omega)
      (score (t+1) t s) ((t+s).choose s)
    rw [score_credit] at h1
    unfold adjusted reduced
    dsimp only
    rw [← add_assoc,add_comm (((t+s).choose s):ℝ)]
    apply add_le_add_left
    refine le_trans (add_le_add (le_refl _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n:=s+1) hq₀))) ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
  rw [probe_lt hd] at hh
  simpa only [adjusted,score,ite_eq_right (by omega : d+1 ≠ t+1),Nat.sub_zero,reduced] using hh

open Polynomial

theorem prog_uniform {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (ht : 1 ≤ t) (hd : d ≤ t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ) :
    |prog (t+1+s) d g a| ≤ reduced (Fintype.card K) t d s := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact general_mass hp ⟨hi,hu,hv,hn⟩ ht hd s (by exact_mod_cast hq)
end Labels
end GammaProg
end
end

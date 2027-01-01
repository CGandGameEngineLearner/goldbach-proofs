import Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika.Satake
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination

/-! ## Whittaker normalization and the determinant identity -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem half_eq (k : Type) [Field k] [Fintype k] (μ : Wt n) :
    (↑((Fintype.card k : ℝ) ^ (-(∑ i : Fin n,
      ∑ j ∈ univ.filter (fun j => i < j), ((μ i - μ j : ℤ) : ℝ)) / 2)) : ℂ)
      = (series k).delta μ := by
  have e : -(∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j),
        ((μ i - μ j : ℤ) : ℝ)) = (CS.weight μ : ℝ) := by
    simp only [CS.weight,sum_filter,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_sub,
      ← sum_neg_distrib, neg_ite, neg_zero, neg_sub]
  rw [e, Real.rpow_div_two_eq_sqrt _ (by positivity),Real.rpow_intCast,Complex.ofReal_zpow]
  rfl

def psi (p : AddChar k ℂ) (x : LaurentSeries k) := p (x.coeff (-1))

omit [Fintype k] in
theorem psi_add (p : AddChar k ℂ) (x y : LaurentSeries k) : psi p (x+y) = psi p x * psi p y := by
  rw [psi,HahnSeries.coeff_add,AddChar.map_add_eq_mul]; rfl

theorem psi_triv (p : AddChar k ℂ) : ∀ x ∈ (series k).O, psi p x = 1 := by
  rintro _ ⟨f,_,rfl⟩
  change p ((f : LaurentSeries k).coeff (-1)) = _
  rw [PowerSeries.coeff_coe,ite_eq_left (by decide)]
  simp

theorem psi_detect {p : AddChar k ℂ} (hp : ∃ a, p a ≠ 1) :
    ∃ b ∈ (series k).O, psi p (b * (series k).π⁻¹) ≠ 1 := by
  obtain ⟨a,ha⟩ := hp
  refine ⟨_,image_mem (PowerSeries.C a),?_⟩
  change p (((↑(PowerSeries.C a) : LaurentSeries k) * (X k)⁻¹).coeff (-1)) ≠ 1
  rw [PowerSeries.coe_C, X, HahnSeries.inv_single,inv_one]
  change p ((HahnSeries.single (0 : ℤ) a * HahnSeries.single (-1 : ℤ) (1 : k)).coeff (-1)) ≠ 1
  rw [HahnSeries.single_mul_single,zero_add,mul_one,HahnSeries.coeff_single_same]
  exact ha

omit [Fintype k] in
theorem psi_phase (p : AddChar k ℂ) (u : GroupOf n (LaurentSeries k)) :
    psi p (simpleSum u) =
      ∏ i : Fin (n - 1), p (HahnSeries.coeff (u.val
        ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩
        ⟨i.1+1, Nat.add_lt_of_lt_sub i.2⟩) (-1)) := by
  let a (i : Fin (n-1)) : Fin n := ⟨i.1,by omega⟩
  let b (i : Fin (n-1)) : Fin n := ⟨i.1+1,by omega⟩
  have h : simpleSum u = ∑ i, u.val (a i) (b i) := by
    let s := (univ : Finset (Fin n)).filter (fun i => i.val + 1 < n)
    unfold simpleSum
    rw [← sum_subset (subset_univ s) (by
      intro i _ hi
      apply sum_eq_zero
      intro j _
      exact ite_eq_right (fun e => hi (mem_filter.mpr ⟨mem_univ _,by omega⟩)))]
    symm
    refine sum_bij (fun i _ => a i) (fun i _ => mem_filter.mpr ⟨mem_univ _,(b i).isLt⟩)
      (fun i _ j _ he => Fin.ext (congrArg (@Fin.val n) he)) ?_ ?_
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      exact ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩
    · intro i _
      rw [sum_eq_single_of_mem (b i) (mem_univ _) (fun j _ hne =>
        ite_eq_right (fun e => hne (Fin.ext e.symm))),ite_eq_left rfl]
  rw [h,psi,HahnSeries.coeff_sum]
  change p (∑ i, (u.val (a i) (b i)).coeff (-1)) = ∏ i, p ((u.val (a i) (b i)).coeff (-1))
  generalize (univ : Finset (Fin (n-1))) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

def alt (z : Param n) (μ : Wt n) :=
  Matrix.det (Matrix.of fun i j : Fin n => (z i : ℂ) ^ (μ j + ((n - 1 - j.1 : ℕ) : ℤ)))
def den (z : Param n) :=
  Matrix.det (Matrix.of fun i j : Fin n => (z i : ℂ) ^ (n - 1 - j.1))

theorem alt_eq (z : Param n) (μ : Wt n) : alt z μ = CS.weyl (fun i => (z i : ℂ)) μ := by
  rw [alt,CS.weyl,← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Fin.val_rev,show n - 1 - i.val = n - (i.val+1) by omega]

theorem den_eq (z : Param n) : den z = CS.weyl (fun i => (z i : ℂ)) 0 := by
  rw [← alt_eq]
  simp [alt,den]

namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}

theorem act_eq {f W : GroupOf n F → ℂ} (hf : D.Good f) (x : GroupOf n F) :
    (∑' y : GroupOf n F ⧸ D.K n, f y.out * W (x*y.out)) = D.act f W x :=
  D.total_tsum hf (fun y => W (x*y))

theorem all_eig (hn : 1 ≤ n) {z : Param n} {W : GroupOf n F → ℂ} (h : D.MinEig z W)
    (f : GroupOf n F → ℂ) (hf : D.HC f) : D.Eig z W f := by
  obtain ⟨_,_,ha⟩ := D.HC_ad hn hf
  exact ha.2.2.2 _ _ h

theorem wh (hn : 1 ≤ n) {ψ : F → ℂ} (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (ht : ∀ x ∈ D.O, ψ x = 1) (hd : ∃ b ∈ D.O, ψ (b * D.π⁻¹) ≠ 1)
    (z : Param n) (hi : Function.Injective z) :
    ∃! W : GroupOf n F → ℂ, W 1 = 1 ∧
      (∀ (u : U F n) (g : GroupOf n F), ∀ h ∈ D.K n,
        W (u.val * g * h) = ψ (simpleSum u.val) * W g) ∧
      (∀ f, D.HC f → D.Eig z W f) ∧
      (∀ μ, ¬Antitone μ → W (D.t μ) = 0) ∧
      (∀ μ, Antitone μ → W (D.t μ) * den z = D.delta μ * alt z μ) := by
  have hz (i) : (z i : ℂ) ≠ 0 := (z i).ne_zero
  obtain ⟨W,⟨hW,hE,h1⟩,_⟩ := Whittaker.exists_unique (by omega : n ≠ 0)
    D.hπ D.res D.disc ha ht hd D.sq D.nz hz 1
  have eq (μ : Wt n) (hm : Antitone μ) : W (D.t μ) * den z = D.delta μ * alt z μ := by
    rw [t,formula (by omega : n ≠ 0) D.hπ D.res ht hd D.sq D.nz hz hW hE,h1,mul_one,
      alt_eq,den_eq,mul_assoc,mul_comm (CS.χ _ _),CS.weyl_mul_χ hz hm]
  have off : ∀ μ, ¬Antitone μ → W (D.t μ) = 0 := support D.hπ D.res.uniformizer hd hW
  refine ⟨W,⟨h1,fun u g h hh => by rw [hW.right _ _ hh,hW.left _ _ u.property],
    D.all_eig hn ⟨hW.right,?_⟩,off,eq⟩,?_⟩
  · intro r hr hr' g
    rw [D.actT hr' hW.right,← operator_eq D.hπ D.res hr' hW]
    exact hE r hr hr' g
  · rintro V ⟨_,hv,_,hv0,hv1⟩
    have nd : den z ≠ 0 := by rw [den_eq]; exact CS.weyl_ne (Units.val_injective.comp hi)
    funext g
    obtain ⟨u,hu,μ,k,hk,rfl⟩ := iwasawa D.hπ D.res.uniformizer D.res.nonunit D.disc g
    have e : V (D.t μ) = W (D.t μ) := by
      by_cases hm : Antitone μ
      · exact mul_right_cancel₀ nd ((hv1 μ hm).trans (eq μ hm).symm)
      · rw [hv0 μ hm,off μ hm]
    exact (hv ⟨u,hu⟩ _ _ hk).trans (by rw [hW.right _ _ hk,hW.left _ _ hu,e])
end LocalData

end LSGL
end

/-! ## Lagrange interpolation and the Poincaré polynomial -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace Mac
open Equiv
variable {n : ℕ} {t : ℂ} {z : Fin n → ℂ}

def c (t x y : ℂ) := (x - t*y) / (x-y)
def pair (f : Fin n → Fin n → ℂ) := ∏ i, ∏ j, if i < j then f i j else 1
def cf (t : ℂ) (z : Fin n → ℂ) := pair (fun i j => c t (z i) (z j))
def len (w : Perm (Fin n)) := (univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ w p.2 < w p.1)).card
def poin (t : ℂ) (n : ℕ) := ∑ w : Perm (Fin n), t ^ len w

theorem prod_ne {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → ℂ) :
    ∏ j ∈ univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  have h : univ.erase i = univ.filter (fun j => j ≠ i) := by ext; simp
  rw [h,prod_filter]; simp only [ne_eq,ite_not]

theorem lagrange (ht : t ≠ 1) (hi : Function.Injective z) (hz : ∀ i, z i ≠ 0) :
    (∑ i, ∏ j ∈ univ.erase i, c t (z i) (z j)) = ∑ i : Fin n, t ^ i.val := by
  let v : Fin (n+1) → ℂ := Fin.cons 0 z
  have hv : Function.Injective v := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [v,hi.eq_iff,hz,Ne.symm (hz _)]
  let p := Lagrange.nodal univ (fun i => t*z i)
  have h := Lagrange.leadingCoeff_eq_sum (s := univ) hv.injOn (P := p)
    (by simp [p, Nat.cast_add])
  have hp : p.leadingCoeff = 1 := Lagrange.nodal_monic
  rw [hp,Fin.sum_univ_succ] at h
  have h0 : p.eval (v 0) / (∏ j ∈ univ.erase 0, (v 0 - v j)) = t ^ n := by
    rw [prod_ne,Fin.prod_univ_succ]
    simp only [p,Lagrange.eval_nodal,v,Fin.cons_zero,Fin.cons_succ,ite_true,one_mul,
      Fin.succ_ne_zero,ite_false,zero_sub,← mul_neg,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hz i))
  have hs (i : Fin n) : p.eval (v i.succ) / (∏ j ∈ univ.erase i.succ, (v i.succ - v j)) =
      (1-t) * ∏ j ∈ univ.erase i, c t (z i) (z j) := by
    have he : (∏ j ∈ univ.erase i.succ, (v i.succ - v j)) =
        z i * ∏ j ∈ univ.erase i, (z i - z j) := by
      rw [prod_ne,Fin.prod_univ_succ,prod_ne]
      simp [v, (Fin.succ_ne_zero i).symm]
    rw [he,show v i.succ = z i from Fin.cons_succ _ _ _, Lagrange.eval_nodal,
      ← mul_prod_erase _ (fun j => z i - t*z j) (mem_univ i)]
    simp only [c,prod_div_distrib]
    rw [show z i - t*z i = (1-t)*z i by ring, mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ (hz i)]
  simp only [h0,hs,← mul_sum] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht))
  rw [← Fin.sum_univ_eq_sum_range (fun i => t ^ i) n |>.symm]
  have hh := geom_sum_mul_neg t n
  rw [mul_comm (1-t) (∑ i ∈ range n, t^i),hh]
  exact (eq_sub_of_add_eq' h.symm)

theorem len_pair (t : ℂ) (w : Perm (Fin n)) :
    t ^ len w = pair (fun i j => if w j < w i then t else 1) := by
  rw [len,← prod_const,prod_filter,Fintype.prod_prod_type]
  unfold pair
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by
    by_cases hij : i < j <;> simp [hij]

theorem pair_rec (f : Fin (n+1) → Fin (n+1) → ℂ) :
    pair f = (∏ j : Fin n, f 0 j.succ) * pair (fun i j : Fin n => f i.succ j.succ) := by
  unfold pair
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ (n := n),Fin.succ_pos]

theorem erase_succ (i : Fin (n+1)) (f : Fin (n+1) → ℂ) :
    ∏ j : Fin n, f (i.succAbove j) = ∏ j ∈ univ.erase i, f j := by
  have he : (univ : Finset (Fin n)).image i.succAbove = univ.erase i := by
    rw [Fin.image_succAbove_univ];ext; simp
  rw [← he,prod_image i.succAbove_right_injective.injOn]

theorem sym_rec (f : Fin (n+2) → Fin (n+2) → ℂ) :
    (∑ w : Perm (Fin (n+2)), pair (fun i j => f (w i) (w j))) =
      ∑ i, (∏ j ∈ univ.erase i, f i j) *
        ∑ v : Perm (Fin (n+1)), pair (fun a b => f (i.succAbove (v a)) (i.succAbove (v b))) := by
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [pair_rec]
  simp only [Perm.decomposeFin'_symm,Perm.decomposeFin'Symm_zero,Perm.decomposeFin'Symm_succ]
  rw [Equiv.prod_comp v (fun j => f i (i.succAbove j)), erase_succ i (f i)]

theorem poin_rec (t : ℂ) (n : ℕ) :
    poin t (n+2) = (∑ i : Fin (n+2), t ^ i.val) * poin t (n+1) := by
  simp only [poin,len_pair]
  rw [sym_rec (fun i j => if j < i then t else 1), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h : (∏ j ∈ univ.erase i, if j < i then t else 1) = t ^ i.val := by
    rw [prod_erase _ (by simp), ← prod_filter, show univ.filter (fun j => j < i) = Iio i by ext;simp,
      prod_const,Fin.card_Iio]
  simp only [h,Fin.succAbove_lt_succAbove_iff]

theorem norm (ht : t ≠ 1) (hi : Function.Injective z) (hz : ∀ i, z i ≠ 0) :
    (∑ w : Perm (Fin n), cf t (z ∘ w)) = poin t n := by
  induction n with
  | zero => simp [poin,cf,pair,len]
  | succ n ih =>
    cases n with
    | zero =>
      have h : ∀ i j : Fin 1, ¬ i < j := fun i j => not_lt.mpr (le_of_eq (Subsingleton.elim j i))
      simp [poin,len,cf,pair,h]
    | succ n =>
      simp only [cf,Function.comp_apply]
      rw [sym_rec (fun i j => c t (z i) (z j)),poin_rec,← lagrange ht hi hz,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      have h := ih (z := z ∘ i.succAbove) (hi.comp (Fin.strictMono_succAbove i).injective) (fun j => hz _)
      exact congrArg ((∏ j ∈ univ.erase i, c t (z i) (z j)) * ·) h

end Mac

end LSGL
end

/-! ## Adjacent transpositions in the spherical sum -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace Mac
open Equiv
variable {n : ℕ} {t : ℂ} {z : Fin n → ℂ}

variable {i j : Fin n}
theorem swap_lt (h : i.val + 1 = j.val) {a b : Fin n} (h₁ : (a,b) ≠ (i,j))
    (h₂ : (a,b) ≠ (j,i)) : swap i j a < swap i j b ↔ a < b := by
  have l : a = i → b ≠ j := fun ha hb => h₁ (by rw [ha,hb])
  have r : a = j → b ≠ i := fun ha hb => h₂ (by rw [ha,hb])
  rw [swap_apply_def,swap_apply_def]
  split_ifs <;> omega

theorem pair_swap (h : i.val + 1 = j.val) (f : Fin n → Fin n → ℂ) :
    ∃ d : ℂ, pair f = f i j * d ∧
      pair (fun a b => f (swap i j a) (swap i j b)) = f j i * d := by
  let s := swap i j
  let A (p : Fin n × Fin n) := if p.1 < p.2 then f p.1 p.2 else 1
  let B (p : Fin n × Fin n) := if s p.1 < s p.2 then f p.1 p.2 else 1
  have H : pair (fun a b => f (s a) (s b)) = ∏ p, B p := by
    rw [← Equiv.prod_comp (Equiv.prodCongr s s) B, Fintype.prod_prod_type]
    simp [pair,B,s]
  have hi : i < j := by omega
  have hn : (j,i) ≠ (i,j) := by simp [hi.ne,hi.ne']
  let T := (univ.erase (i,j)).erase (j,i)
  have g (C : Fin n × Fin n → ℂ) : (∏ p, C p) = C (i,j) * (C (j,i) * ∏ p ∈ T, C p) := by
    rw [← mul_prod_erase univ C (mem_univ (i,j)),
      ← mul_prod_erase (univ.erase (i,j)) C (mem_erase.mpr ⟨hn,mem_univ _⟩)]
  have he : (∏ p ∈ T, B p) = ∏ p ∈ T, A p := by
    apply prod_congr rfl
    rintro ⟨a,b⟩ hp
    obtain ⟨h₂,hp⟩ := mem_erase.mp hp
    exact if_congr (swap_lt h (mem_erase.mp hp).1 h₂) rfl rfl
  refine ⟨∏ p ∈ T, A p,?_,?_⟩
  · have e : pair f = ∏ p, A p := (Fintype.prod_prod_type A).symm
    rw [e,g]
    simp [A,hi,not_lt.mpr hi.le]
  · rw [H,g,he]
    simp [B,s,hi,not_lt.mpr hi.le]

def raw (t : ℂ) (z : Param n) (μ : Wt n) :=
  ∑ w : Perm (Fin n), cf t (fun i => (z (w i) : ℂ)) * mon (z ∘ w) μ

theorem swap_mon (z : Param n) (μ : Wt n) (s : Perm (Fin n)) :
    mon (z ∘ s) μ = mon z (μ ∘ s.symm) := by
  unfold mon
  rw [← Equiv.prod_comp s (fun i => (z i : ℂ) ^ (μ ∘ s.symm) i)]
  simp

theorem swap_raw (t : ℂ) (z : Param n) (hi : Function.Injective z)
    (h : i.val + 1 = j.val) {μ : Wt n} (hm : μ i + 1 = μ j) :
    raw t z μ = t * raw t z (μ ∘ swap i j) := by
  let s := swap i j
  let A (w : Perm (Fin n)) := cf t (fun a => (z (w a) : ℂ))
  let B (w : Perm (Fin n)) (ν : Wt n) := mon (z ∘ w) ν
  have he (ν : Wt n) :
      2 * raw t z ν = ∑ w : Perm (Fin n), (A w * B w ν + A (w*s) * B (w*s) ν) := by
    rw [two_mul, sum_add_distrib]
    exact congrArg (raw t z ν + ·) (Equiv.sum_comp (Equiv.mulRight s) (fun w => A w * B w ν)).symm
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [he,mul_left_comm,he, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  let x := (z (w i) : ℂ)
  let y := (z (w j) : ℂ)
  have hij : i ≠ j := by omega
  have hxy : x ≠ y := fun e => hij (w.injective (hi (Units.ext e)))
  obtain ⟨d,ha,hb⟩ := pair_swap h (fun a b => c t (z (w a)) (z (w b)))
  have ha' : A w = c t x y * d := ha
  have hb' : A (w*s) = c t y x * d := hb
  let ν := fun a => if a = j then μ i else μ a
  have hv : ν ∘ s = ν := by
    funext a
    simp only [Function.comp_apply,ν,s,swap_apply_def]
    split_ifs <;> first | rfl | subst_vars; rfl | omega
  have ev : μ = ν + column {j} := by
    funext a
    simp only [Pi.add_apply,column,ν,mem_singleton]
    split <;> subst_vars <;> simp [hm]
  have ev' : μ ∘ s = ν + column {i} := by
    funext a
    have ee := congrFun hv a
    change ν (s a) = ν a at ee
    rw [Function.comp_apply,congrFun ev (s a), Pi.add_apply,ee, Pi.add_apply]
    simp only [column,mem_singleton,s,swap_apply_eq_iff,swap_apply_right]
  have bm (v : Perm (Fin n)) : B v μ = B v ν * (z (v j) : ℂ) := by
    unfold B
    rw [ev,mon_add,mon_col,prod_singleton]
    rfl
  have bm' (v : Perm (Fin n)) : B v (μ ∘ s) = B v ν * (z (v i) : ℂ) := by
    unfold B
    rw [ev',mon_add,mon_col,prod_singleton]
    rfl
  have be : B (w*s) ν = B w ν := by
    change mon ((z ∘ w) ∘ s) ν = _
    rw [swap_mon,show s.symm = s from rfl,hv]
  rw [ha',hb',bm,bm,bm',bm',be]
  simp only [Perm.mul_apply,s,swap_apply_left,swap_apply_right]
  change c t x y * d * (B w ν * y) + c t y x * d * (B w ν * x) =
    t * (c t x y * d * (B w ν * x) + c t y x * d * (B w ν * y))
  have hh : c t x y * y + c t y x * x = t * (c t x y * x + c t y x * y) := by
    unfold c
    rw [show y-x = -(x-y) by ring,div_neg]
    have hne := sub_ne_zero.mpr hxy
    field_simp
    ring
  linear_combination d * B w ν * hh

theorem delta_pair (Q : ℂ) (hQ : Q ≠ 0) (μ : Wt n) :
    CS.halfModulus Q μ = pair (fun a b => Q ^ (μ b - μ a)) := by
  have aux (f : Fin n → ℤ) (s : Finset (Fin n)) : Q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, Q ^ (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [sum_insert hi,prod_insert hi,zpow_add₀ hQ,ih]
  simp only [CS.halfModulus,CS.weight,pair,aux]
  exact prod_congr rfl fun a _ => prod_congr rfl fun b _ => by split <;> simp

theorem delta_swap (Q : ℂ) (hQ : Q ≠ 0) (h : i.val+1 = j.val)
    {μ : Wt n} (hm : μ i + 1 = μ j) :
    CS.halfModulus Q μ = Q ^ 2 * CS.halfModulus Q (μ ∘ swap i j) := by
  obtain ⟨d,ha,hb⟩ := pair_swap h (fun a b => Q ^ (μ b - μ a))
  rw [delta_pair Q hQ, delta_pair Q hQ,ha]
  simp only [Function.comp_apply]
  rw [hb, show μ i - μ j = -1 by omega, show μ j - μ i = 1 by omega,zpow_one,zpow_neg_one]
  field_simp

end Mac

end LSGL
end

/-! ## Straightening and the radial eigenrelation -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace Mac
open Equiv
variable {n : ℕ} {t : ℂ} {z : Fin n → ℂ}

def rad (Q : ℂ) (z : Param n) (μ : Wt n) :=
  CS.halfModulus Q μ * raw (Q^2)⁻¹ z μ / poin (Q^2)⁻¹ n

theorem poin_ne (q : ℕ) (hq : 0 < q) (n : ℕ) : poin (q : ℂ)⁻¹ n ≠ 0 := by
  have h : 0 < ∑ w : Perm (Fin n), (q : ℝ)⁻¹ ^ len w :=
    sum_pos (fun _ _ => by positivity) univ_nonempty
  simpa [poin] using Complex.ofReal_ne_zero.mpr h.ne'

theorem raw_pieri (t : ℂ) (z : Param n) (μ : Wt n) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r, raw t z (μ + column S)) =
    CS.e (fun i => (z i : ℂ)) r * raw t z μ := by
  simp only [raw,mon_add,mon_col]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have e : CS.e (fun i => (z i : ℂ)) r =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∏ j ∈ S, (z (w j) : ℂ) := by
    rw [CS.e,CS.subset_rename w r (fun S => ∏ j ∈ S, (z j : ℂ))]
    simp [prod_map]
  rw [e,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  simp only [Function.comp_apply]
  ring

theorem rad_pieri (Q : ℂ) (hQ : Q ≠ 0) (z : Param n) (μ : Wt n) (r : ℕ) :
    CS.hecke Q r (rad Q z) μ = eigval Q z r * rad Q z μ := by
  unfold CS.hecke rad eigval
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  calc
    _ = Q ^ (r*(n-r)) * CS.halfModulus Q μ *
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, raw (Q^2)⁻¹ z (μ + column S) := by
      rw [mul_sum]
      refine sum_congr rfl fun S hs => ?_
      rw [← mul_assoc,CS.halfModulus_shift hQ, (mem_powersetCard.mp hs).2]
      rfl
    _ = _ := by rw [raw_pieri];ring

theorem rad_swap (Q : ℂ) (hQ : Q ≠ 0) {z : Param n} (hi : Function.Injective z)
    {i j : Fin n} (h : i.val+1 = j.val) {μ : Wt n} (hm : μ i+1 = μ j) :
    rad Q z μ = rad Q z (μ ∘ swap i j) := by
  rw [rad,rad,delta_swap Q hQ h hm,swap_raw _ z hi h hm, mul_mul_mul_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 hQ),one_mul]

theorem get_ascent {ν : Wt n} (h : ¬Antitone ν) :
    ∃ i j : Fin n, i.val+1 = j.val ∧ ν i < ν j := by
  cases n with
  | zero => exact (h fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i.castSucc,i.succ,rfl,hi⟩

theorem rad_ord (Q : ℂ) (hQ : Q ≠ 0) {z : Param n} (hi : Function.Injective z)
    {μ : Wt n} (hm : Antitone μ) (S : Finset (Fin n)) :
    rad Q z (ord (μ + column S)) = rad Q z (μ + column S) := by
  generalize he : (∑ i ∈ S, i.val) = d
  induction d using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    by_cases hd : Antitone (μ + column S)
    · rw [ord_eq hd]
    obtain ⟨i,j,hij,hlt⟩ := get_ascent hd
    have hij' : i < j := by omega
    have hv := hm hij'.le
    simp only [Pi.add_apply,column] at hlt
    have hh : i ∉ S ∧ j ∈ S ∧ μ i = μ j := by
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp [hiS,hjS] at hlt ⊢ <;> omega
    obtain ⟨hx,hy,hv'⟩ := hh
    let T := insert i (S.erase j)
    have e : (μ + column S) ∘ swap i j = μ + column T := by
      funext a
      by_cases ha : a = i
      · subst a; simp [T,column,hy,hv']
      by_cases hb : a = j
      · subst a; simp [T,column,hx,hv',hij'.ne']
      simp [T,column,ha,hb,swap_apply_of_ne_of_ne ha hb]
    have hw : (μ + column S) i + 1 = (μ + column S) j := by simp [column,hx,hy,hv']
    have hT : (∑ x ∈ T, x.val) < d := by
      unfold T
      rw [sum_insert (fun h => hx (mem_erase.mp h).2)]
      rw [← sum_erase_add _ (fun x => x.val) hy] at he
      omega
    exact (congrArg (rad Q z) (ord_perm (μ+column S) (swap i j)).symm).trans
      (by rw [e,ih _ hT T rfl,← e];exact (rad_swap Q hQ hi hij hw).symm)

theorem zero_rad (Q : ℂ) {q : ℕ} (hq : 1 < q) (he : Q ^ 2 = q) (z : Param n)
    (hi : Function.Injective z) : rad Q z 0 = 1 := by
  have ht : (q : ℂ)⁻¹ ≠ 1 := inv_ne_one.mpr (by exact_mod_cast hq.ne')
  rw [rad,CS.halfModulus_zero,he,one_mul,raw]
  simp only [mon,Pi.zero_apply,zpow_zero,prod_const_one,mul_one]
  have h := norm ht (Units.val_injective.comp hi) (fun i => (z i).ne_zero)
  exact div_eq_of_eq_mul (poin_ne q (by omega) n) (by rw [one_mul];exact h)

theorem c_eq (t : ℂ) (x y : ℂˣ) : c t x y =
    (1 - t * (y : ℂ) * (x : ℂ)⁻¹) / (1 - (y : ℂ) * (x : ℂ)⁻¹) := by
  rw [c, ← mul_div_mul_right _ _ (inv_ne_zero x.ne_zero)]
  simp only [sub_mul,mul_inv_cancel₀ x.ne_zero]

theorem cf_eq (t : ℂ) (z : Param n) (w : Perm (Fin n)) :
    cf t (fun i => (z (w i) : ℂ)) =
    ∏ i, ∏ j ∈ univ.filter (fun j => i < j),
       (1 - t * (z (w j) : ℂ) * (z (w i) : ℂ)⁻¹) /
       (1 - (z (w j) : ℂ) * (z (w i) : ℂ)⁻¹) := by
  simp only [cf,pair,prod_filter,c_eq]

end Mac

end LSGL
end

/-! ## Extension from the dominant chamber -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

open Mac
def cart (x : GroupOf n F) := (D.cartan x).choose

theorem cart_mem (x : GroupOf n F) : x ∈ D.cell (D.cart x) := (D.cartan x).choose_spec.1.2
theorem cart_dom (x : GroupOf n F) : Antitone (D.cart x) := (D.cartan x).choose_spec.1.1

theorem cart_bi (k : GroupOf n F) (hk : k ∈ D.K n) (l : GroupOf n F) (hl : l ∈ D.K n)
    (x : GroupOf n F) : D.cart (k*x*l) = D.cart x := by
  apply (D.cartan (k*x*l)).unique (D.cartan (k*x*l)).choose_spec.1
  refine ⟨D.cart_dom x,?_⟩
  obtain ⟨a,ha,b,hb,e⟩ := D.cart_mem x
  refine ⟨k*a,(D.K n).mul_mem hk ha,b*l,(D.K n).mul_mem hb hl,?_⟩
  conv_lhs => rw [e]
  group

theorem cart_t (μ : Wt n) : D.cart (D.t μ) = ord μ := by
  apply (D.cartan (D.t μ)).unique (D.cartan (D.t μ)).choose_spec.1
  exact ⟨ord_dom μ,D.sort_cell (μ := μ) ⟨1,(D.K n).one_mem,1,(D.K n).one_mem,by simp⟩⟩

theorem br {W : GroupOf n F → ℂ} (h : D.Bivar W) : D.Right W := by
  intro g k hk
  simpa using h 1 (D.K n).one_mem k hk g

theorem act_bi (hf : D.Good f) {W : GroupOf n F → ℂ} (h : D.Bivar W) :
    D.Bivar (D.act f W) := by
  intro k hk l hl x
  rw [D.stable hf (D.br h) _ _ hl]
  have hh (y : GroupOf n F) : W (k*x*y) = W (x*y) := by
    simpa only [mul_one,mul_assoc] using h k hk 1 (D.K n).one_mem (x*y)
  simp only [act,basic hf,hh]

theorem radial_bi {W : GroupOf n F → ℂ} (h : D.Bivar W) (μ : Wt n) (hm : Antitone μ)
    {r : ℕ} (hr : r ≤ n) :
    D.act (D.T n r) W (D.t μ) = CS.hecke D.Q r (fun ν => W (D.t ν)) μ := by
  rw [D.actT hr (D.br h),convolution,CS.hecke]
  refine sum_congr rfl fun S _ => ?_
  have eq (v : ↥(slots S) → Fin D.size) :
      W (D.t μ * rep D.hπ D.lift S v) = W (D.t (μ + column S)) := by
    have hs := block_sparse D.lift S v
    have hc := shear_mem (twist_sparse D.π μ hs)
      (twist_integral D.res.uniformizer hm hs (block_integral D.res.integral S v))
    rw [rep,← mul_assoc,t,torus_shear,mul_assoc,torus_add]
    simpa only [mul_one] using h _ hc 1 (D.K n).one_mem (D.t (μ + column S))
  simp only [eq,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_slots,nsmul_eq_mul,Nat.cast_pow,D.sq]
  rfl

def omegaFn (z : Param n) (x : GroupOf n F) := rad D.Q z (D.cart x)
theorem omega_bi (z : Param n) : D.Bivar (D.omegaFn z) := by
  intro k hk l hl x
  rw [omegaFn,D.cart_bi k hk l hl,omegaFn]

theorem omega_t (z : Param n) {μ : Wt n} (hm : Antitone μ) :
    D.omegaFn z (D.t μ) = rad D.Q z μ := by rw [omegaFn,D.cart_t,ord_eq hm]

theorem omega_min (z : Param n) (hi : Function.Injective z) :
    D.MinEig z (D.omegaFn z) := by
  refine ⟨D.br (D.omega_bi z), ?_⟩
  intro r _ hr x
  have hm := D.cart_dom x
  rw [D.bivar_cell (D.act_bi (D.goodT hr) (D.omega_bi z)) (D.cart_mem x),
    D.bivar_cell (D.omega_bi z) (D.cart_mem x),
    D.radial_bi (D.omega_bi z) _ hm hr,D.omega_t z hm,← rad_pieri _ D.nz]
  unfold CS.hecke
  refine sum_congr rfl fun S _ => ?_
  change _ * D.omegaFn z (D.t (D.cart x + column S)) = _
  rw [omegaFn,D.cart_t,rad_ord _ D.nz hi hm]
  rfl

theorem omega_full (hn : 1 ≤ n) (hq : 1 < D.size) (z : Param n) (hi : Function.Injective z) :
    ∃! W : GroupOf n F → ℂ, W 1 = 1 ∧ D.Bivar W ∧
      (∀ f, D.HC f → D.Eig z W f) ∧
      (∀ μ, Antitone μ → W (D.t μ) * poin (D.size : ℂ)⁻¹ n =
        D.delta μ * raw (D.size : ℂ)⁻¹ z μ) := by
  have hne := poin_ne D.size (by omega) n
  have ev (μ : Wt n) (hm : Antitone μ) : D.omegaFn z (D.t μ) * poin (D.size : ℂ)⁻¹ n =
      D.delta μ * raw (D.size : ℂ)⁻¹ z μ := by
    rw [D.omega_t z hm,rad,D.sq,div_mul_cancel₀ _ hne]
  refine ⟨_,⟨?_,D.omega_bi z,D.all_eig hn (D.omega_min z hi),ev⟩,?_⟩
  · have h := D.omega_t z (μ := 0) antitone_const
    rw [t,torus_zero] at h
    exact h.trans (zero_rad D.Q hq D.sq z hi)
  · rintro V ⟨_,hv,_,ht⟩
    funext x
    rw [D.bivar_cell hv (D.cart_mem x),D.bivar_cell (D.omega_bi z) (D.cart_mem x)]
    exact mul_right_cancel₀ hne ((ht _ (D.cart_dom x)).trans (ev _ (D.cart_dom x)).symm)

end LocalData

end LSGL
end

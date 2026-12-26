import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

/-!
# Finite polynomial substitution matrices

Rows are monomials in the variables at the next time. Columns are
monomials at the current time. Truncation keeps total degree at most N.
Translations act exactly on the truncated space.
-/

noncomputable section
open scoped Classical BigOperators Kronecker
open MvPolynomial Finset

namespace RootTransfer

abbrev Idx (σ : Type) := σ →₀ ℕ

def Cut (σ : Type) (N : ℕ) := {d : Idx σ // d.degree ≤ N}

variable {σ R I : Type} [CommRing R] {N : ℕ}

instance [Finite σ] : Fintype (Cut σ N) := (Finsupp.finite_of_degree_le N).fintype

def Cut.val (u : Cut σ N) : Idx σ := u.1

theorem Cut.prop (u : Cut σ N) : u.val.degree ≤ N := u.2

theorem Cut.inj : Function.Injective (Cut.val (σ:=σ) (N:=N)) :=
  fun _ _ => Subtype.ext

def Cut.mk (d : Idx σ) (h : d.degree ≤ N) : Cut σ N := ⟨d,h⟩

def mono (H : σ → R) (d : Idx σ) := ∏ i ∈ d.support, H i ^ d i

theorem mono_all [Fintype σ] (H : σ → R) (d : Idx σ) :
    mono H d = ∏ i, H i ^ d i :=
  Finsupp.prod_fintype d (fun i r => H i ^ r) (by simp)

theorem mono_X (d : Idx σ) : mono X d = (monomial d (1:R)) := by
  rw [monomial_eq,map_one,one_mul]
  rfl

theorem map_mono {S : Type} [CommRing S] (f : R →+* S) (H : σ → R) (d : Idx σ) :
    f (mono H d) = mono (f ∘ H) d := by simp [mono]

theorem subst_mono (G H : σ → MvPolynomial σ R) (d : Idx σ) :
    bind₁ G (mono H d) = mono (fun i => bind₁ G (H i)) d := by simp [mono]

theorem mono_degree (H : σ → MvPolynomial σ R) (h : ∀ i, (H i).totalDegree ≤ 1)
    (d : Idx σ) : (mono H d).totalDegree ≤ d.degree := by
  unfold mono
  apply (totalDegree_finsetProd _ _).trans
  rw [Finsupp.degree_apply]
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (h i)

theorem subst_expansion (H : σ → MvPolynomial σ R) (P : MvPolynomial σ R) (e : Idx σ) :
    (bind₁ H P).coeff e = ∑ d ∈ P.support, P.coeff d * (mono H d).coeff e := by
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  exact sum_congr rfl fun d _ => by rw [bind₁_monomial,coeff_C_mul]; rfl

variable [Finite σ]

theorem cut_subst (H : σ → MvPolynomial σ R) {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ N) (e : Idx σ) :
    (∑ d : Cut σ N, P.coeff d.val * (mono H d.val).coeff e) = (bind₁ H P).coeff e := by
  rw [subst_expansion,← Finset.sum_filter_of_ne (s:=univ) (p:=fun d : Cut σ N => d.val ∈ P.support)
    (by intro d _ h; exact mem_support_iff.mpr (left_ne_zero_of_mul h))]
  refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
  · exact fun d h => (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Cut.inj h
  · intro d hd
    exact ⟨Cut.mk d ((le_totalDegree hd).trans hP),mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  · intro d hd; rfl

def subst (N : ℕ) (H : σ → MvPolynomial σ R) : Matrix (Cut σ N) (Cut σ N) R :=
  .of fun d e => (mono H d.val).coeff e.val

def drift (x : σ → R) (s : σ) : MvPolynomial σ R := C (x s) + X s

omit [Finite σ] in
theorem drift_deg [Nontrivial R] (x : σ → R) (s : σ) : (drift x s).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  simp

def shift (N : ℕ) (x : σ → R) : Matrix (Cut σ N) (Cut σ N) R := subst N (drift x)

theorem subst_mul {G : σ → MvPolynomial σ R} (hG : ∀ i, (G i).totalDegree ≤ 1)
    (H : σ → MvPolynomial σ R) :
    subst N G * subst N H = subst N (fun i => bind₁ H (G i)) := by
  ext d e
  rw [Matrix.mul_apply]
  simp only [subst,Matrix.of_apply]
  rw [cut_subst H ((mono_degree G hG d.val).trans d.prop),subst_mono]

omit [Finite σ] in
theorem subst_X [DecidableEq (Cut σ N)] :
    subst N (X : σ → MvPolynomial σ R) = 1 := by
  ext d e
  simp only [subst,Matrix.of_apply,mono_X,coeff_monomial,Matrix.one_apply,Cut.inj.eq_iff]

theorem shift_neg [Nontrivial R] [DecidableEq (Cut σ N)] (x : σ → R) :
    shift N x * shift N (-x) = 1 := by
  rw [shift,shift,subst_mul (drift_deg x),← subst_X]
  congr 1
  funext i
  simp [drift,← add_assoc]

def block (N : ℕ) (H : σ → MvPolynomial σ R) (W : Matrix I I (MvPolynomial σ R)) :
    Matrix (I × Cut σ N) (I × Cut σ N) R :=
  .of fun i j => (W i.1 j.1 * mono H i.2.val).coeff j.2.val

variable [DecidableEq I] [Fintype I]

def transport (I : Type) [DecidableEq I] (N : ℕ) (x : σ → R) :
    Matrix (I × Cut σ N) (I × Cut σ N) R :=
  (1 : Matrix I I R) ⊗ₖ shift N x

theorem transport_inv [Nontrivial R] [DecidableEq (Cut σ N)] (x : σ → R) :
    transport I N x * transport I N (-x) = 1 := by
  rw [transport,transport,← Matrix.mul_kronecker_mul,one_mul,shift_neg,Matrix.one_kronecker_one]

theorem block_transport (H : σ → MvPolynomial σ R) (W : Matrix I I (MvPolynomial σ R))
    (x : σ → R) (i j : I × Cut σ N) :
    (block N H W * transport I N x) i j =
    ∑ d : Cut σ N, (W i.1 j.1 * mono H i.2.val).coeff d.val *
      (mono (drift x) d.val).coeff j.2.val := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [block,transport,shift,subst,Matrix.one_apply,mul_ite,ite_mul]

theorem transport_block [Nontrivial R] (H : σ → MvPolynomial σ R)
    (W : Matrix I I (MvPolynomial σ R)) (y : σ → R) (i j : I × Cut σ N) :
    (transport I N y * block N H W) i j =
    (W i.1 j.1 * mono (fun a => C (y a) + H a) i.2.val).coeff j.2.val := by
  have he : W i.1 j.1 * mono (fun a => C (y a) + H a) i.2.val =
      ∑ d : Cut σ N, C ((mono (drift y) i.2.val).coeff d.val) * (W i.1 j.1 * mono H d.val) := by
    simp_rw [← mul_assoc,mul_comm (C _) (W _ _),mul_assoc,← Finset.mul_sum]
    congr 1
    ext e
    rw [coeff_sum]
    simp_rw [coeff_C_mul]
    rw [cut_subst H ((mono_degree _ (drift_deg y) i.2.val).trans i.2.prop),subst_mono]
    simp [drift]
  rw [he,coeff_sum,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [block,transport,shift,subst,Matrix.one_apply,ite_mul,coeff_C_mul]

def move (x : σ → R) (P : MvPolynomial σ R) := bind₁ (drift x) P

def centre (x y : σ → R) (H : σ → MvPolynomial σ R) (a : σ) :=
  move x (H a) - C (y a)

theorem transport_centre [Nontrivial R] (H : σ → MvPolynomial σ R)
    (W : Matrix I I (MvPolynomial σ R)) (x y : σ → R) (i j : I × Cut σ N) :
    (transport I N y * block N (centre x y H) (W.map (move x))) i j =
      (move x (W i.1 j.1 * mono H i.2.val)).coeff j.2.val := by
  rw [transport_block]
  simp only [Matrix.map_apply,centre,add_sub_cancel,move,map_mul,subst_mono]

theorem intertwine_low [Nontrivial R] (H : σ → MvPolynomial σ R)
    (W : Matrix I I (MvPolynomial σ R)) (x y : σ → R) (i j : I × Cut σ N)
    (h : (W i.1 j.1 * mono H i.2.val).totalDegree ≤ N) :
    (block N H W * transport I N x) i j =
    (transport I N y * block N (centre x y H) (W.map (move x))) i j := by
  rw [block_transport,cut_subst _ h,transport_centre,move]

end RootTransfer

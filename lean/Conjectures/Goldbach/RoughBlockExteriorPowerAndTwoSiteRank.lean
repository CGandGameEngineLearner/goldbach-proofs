import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

namespace ClackyBlockExt
open Matrix Polynomial
noncomputable section
def T {r k:ℕ} (C:Matrix (Fin r) (Fin k) ℂ) (X:Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin r⊕Fin k) (Fin r⊕Fin k) ℂ :=
  Matrix.fromBlocks 0 C C.conjTranspose X
def M {k:ℕ} (D X:Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k⊕Fin k) (Fin k⊕Fin k) ℂ :=
  Matrix.fromBlocks 0 1 D X
def P {n:Type} [Fintype n] [DecidableEq n] (A:Matrix n n ℂ) : Polynomial ℂ :=
  ((1 : Matrix n n (Polynomial ℂ)) + (Polynomial.X:Polynomial ℂ) • (A.map Polynomial.C)).det
theorem compression {r k:ℕ} (C:Matrix (Fin r) (Fin k) ℂ) (X:Matrix (Fin k) (Fin k) ℂ) :
    P (T C X*T C X) = P (M (C.conjTranspose*C) X * M (C.conjTranspose*C) X) := by
  let D:=C.conjTranspose*C
  let L : Matrix (Fin r⊕Fin k) (Fin k⊕Fin k) ℂ := fromBlocks C 0 0 1
  let R : Matrix (Fin k⊕Fin k) (Fin r⊕Fin k) ℂ := fromBlocks C.conjTranspose X (X*C.conjTranspose) (D+X*X)
  have ht : T C X*T C X=L*R := by simp [T,L,R,D,fromBlocks_multiply]
  have hm : M D X*M D X=R*L := by simp [M,L,R,D,fromBlocks_multiply,Matrix.mul_assoc]
  unfold P
  rw [ht,hm,Matrix.map_mul,Matrix.map_mul]
  rw [←Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]
end
end ClackyBlockExt



namespace ClackyBlockExt
open Matrix Polynomial
noncomputable section
theorem P_charpoly {n:Type} [Fintype n] [DecidableEq n] (A:Matrix n n ℂ) (hA:IsUnit A.det) :
    P A = (-A⁻¹).charpoly * Polynomial.C A.det := by
  have H : (Matrix.charmatrix (-A⁻¹))*(A.map Polynomial.C) =
      1 + (Polynomial.X:Polynomial ℂ) • A.map Polynomial.C := by
    rw [Matrix.charmatrix]
    change (Matrix.scalar n (Polynomial.X:Polynomial ℂ) - (-A⁻¹).map Polynomial.C) * A.map Polynomial.C = _
    rw [Matrix.map_neg,sub_neg_eq_add,Matrix.add_mul,←Matrix.map_mul,Matrix.nonsing_inv_mul A hA]
    · simp [←Matrix.smul_eq_diagonal_mul,add_comm]
    · intro a; exact map_neg _ _
  unfold P Matrix.charpoly
  rw [←H,Matrix.det_mul]
  change _ * (Polynomial.C.mapMatrix A).det = _
  rw [←RingHom.map_det]
theorem P_coeffs {n:Type} [Fintype n] [DecidableEq n] [Nonempty n] (A:Matrix n n ℂ) (hA:IsUnit A.det) :
    (∀ j:ℕ,Fintype.card n<j→(P A).coeff j=0) ∧
    (P A).coeff (Fintype.card n) = A.det ∧
    (P A).coeff (Fintype.card n-1)/(P A).coeff (Fintype.card n) = A⁻¹.trace := by
  rw [P_charpoly A hA]
  have Hdeg : (-A⁻¹).charpoly.natDegree=Fintype.card n := Matrix.charpoly_natDegree_eq_dim _
  have Hmon : (-A⁻¹).charpoly.Monic := Matrix.charpoly_monic _
  have Hcoeff : (-A⁻¹).charpoly.coeff (Fintype.card n)=1 := by
    rw [←Hdeg]
    exact Hmon.coeff_natDegree
  have Hnext : (-A⁻¹).charpoly.coeff (Fintype.card n-1)=A⁻¹.trace := by
    have H:=Matrix.trace_eq_neg_charpoly_coeff (-A⁻¹)
    rw [Matrix.trace_neg] at H
    exact (neg_injective H).symm
  constructor
  · intro j hj
    rw [Polynomial.coeff_mul_C,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  rw [Polynomial.coeff_mul_C,Hcoeff,one_mul]
  refine ⟨rfl,?_⟩
  rw [Polynomial.coeff_mul_C,Hnext]
  exact mul_div_cancel_right₀ _ hA.ne_zero
end
end ClackyBlockExt

namespace ClackyBlockExt
open Matrix Polynomial
noncomputable section
variable {k:ℕ}
def J : Matrix (Fin k⊕Fin k) (Fin k⊕Fin k) ℂ := fromBlocks (-1) 0 0 1
def S : Matrix (Fin k⊕Fin k) (Fin k⊕Fin k) ℂ := fromBlocks 0 1 1 0
def B (D X:Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k⊕Fin k) (Fin k⊕Fin k) ℂ :=
  fromBlocks (-(D⁻¹*X)) D⁻¹ 1 0
theorem P_mul_comm {n:Type} [Fintype n] [DecidableEq n] (A B:Matrix n n ℂ) :
    P (A*B)=P (B*A) := by
  unfold P
  rw [Matrix.map_mul,Matrix.map_mul,←Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]
theorem J_sq : (J (k:=k))*J=1 := by
  simp [J,fromBlocks_multiply,fromBlocks_one]
theorem M_even (D X:Matrix (Fin k) (Fin k) ℂ) :
    P (M D (-X)*M D (-X))=P (M D X*M D X) := by
  have H : M D (-X)*M D (-X)=J*(M D X*M D X)*J := by
    simp [M,J,fromBlocks_multiply]
  rw [H,P_mul_comm,←Matrix.mul_assoc,J_sq,Matrix.one_mul]
theorem M_det_sq (D X:Matrix (Fin k) (Fin k) ℂ) :
    (M D X*M D X).det=D.det^2 := by
  have hS : (S (k:=k))*S=1 := by simp [S,fromBlocks_multiply,fromBlocks_one]
  have hSM : S*M D X=fromBlocks D X 0 1 := by simp [S,M,fromBlocks_multiply]
  have h1 := congrArg Matrix.det hS
  have h2 := congrArg Matrix.det hSM
  rw [Matrix.det_mul,Matrix.det_one] at h1
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one] at h2
  rw [Matrix.det_mul,←h2]
  linear_combination -(M D X).det^2*h1
theorem M_B (D X:Matrix (Fin k) (Fin k) ℂ) (hD:IsUnit D.det) :
    M D X * B D X = 1 ∧ B D X*M D X=1 := by
  constructor
  · simp [M,B,fromBlocks_multiply,fromBlocks_one,Matrix.mul_nonsing_inv_cancel_left _ _ hD,Matrix.mul_nonsing_inv D hD]
  · simp [M,B,fromBlocks_multiply,fromBlocks_one,Matrix.nonsing_inv_mul D hD]
theorem M_inv_sq (D X:Matrix (Fin k) (Fin k) ℂ) (hD:IsUnit D.det) :
    (M D X*M D X)⁻¹ = B D X*B D X := by
  have hd : IsUnit (M D X*M D X).det := by rw [M_det_sq]; exact hD.pow _
  have hMB := (M_B D X hD).1
  have H : (M D X*M D X)*(B D X*B D X)=1 := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (M D X) (B D X),hMB,Matrix.one_mul,hMB]
  calc
    _ = (M D X*M D X)⁻¹*1 := by rw [Matrix.mul_one]
    _ = (M D X*M D X)⁻¹*((M D X*M D X)*(B D X*B D X)) := by rw [H]
    _ = _ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd]
theorem M_trace_inv_sq (D X:Matrix (Fin k) (Fin k) ℂ) (hD:IsUnit D.det) :
    ((M D X*M D X)⁻¹).trace = 2*D⁻¹.trace+(D⁻¹*X*D⁻¹*X).trace := by
  rw [M_inv_sq D X hD]
  have H : B D X*B D X=fromBlocks ((D⁻¹*X)*(D⁻¹*X)+D⁻¹) (-(D⁻¹*X)*D⁻¹) (-(D⁻¹*X)) D⁻¹ := by
    simp [B,fromBlocks_multiply]
  rw [H]
  simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type, Finset.sum_add_distrib,Matrix.mul_assoc]
  ring
end
end ClackyBlockExt


namespace ClackyBlockExt
open Matrix
open scoped ComplexOrder
noncomputable section
theorem positivity {r k:ℕ} (C:Matrix (Fin r) (Fin k) ℂ) (X:Matrix (Fin k) (Fin k) ℂ)
    (hX:X.IsHermitian) (hD:IsUnit (C.conjTranspose*C).det) :
    let D:=C.conjTranspose*C
    0≤((D⁻¹*X*D⁻¹*X).trace).re ∧ (((D⁻¹*X*D⁻¹*X).trace).re=0 ↔ X=0) := by
  dsimp only
  let D:=C.conjTranspose*C
  let E:=D⁻¹
  let F:=C*E
  let Y:=F*X*F.conjTranspose
  have hE : E.IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self C).inv
  have hFF : F.conjTranspose*F=E := by
    unfold F
    rw [Matrix.conjTranspose_mul,hE.eq,Matrix.mul_assoc,←Matrix.mul_assoc C.conjTranspose C E]
    change E*(D*E)=E
    rw [Matrix.mul_nonsing_inv D hD,Matrix.mul_one]
  have hY : Y.IsHermitian := by
    unfold Y
    simpa only [Matrix.conjTranspose_conjTranspose] using (Matrix.isHermitian_conjTranspose_mul_mul F.conjTranspose hX)
  have htrace : (E*X*E*X).trace=(Y.conjTranspose*Y).trace := by
    rw [hY.eq]
    unfold Y
    calc
      _ = ((F.conjTranspose*F)*X*(F.conjTranspose*F)*X).trace := by rw [hFF]
      _ = (F.conjTranspose*(F*X*F.conjTranspose*F*X)).trace := by simp [Matrix.mul_assoc]
      _ = ((F*X*F.conjTranspose*F*X)*F.conjTranspose).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp [Matrix.mul_assoc]
  have hnon := (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg
  have hr := Complex.nonneg_iff.mp hnon
  change 0≤((E*X*E*X).trace).re ∧ (((E*X*E*X).trace).re=0 ↔ X=0)
  rw [htrace]
  refine ⟨hr.1,?_⟩
  constructor
  · intro h
    have hz : (Y.conjTranspose*Y).trace=0 := by
      apply Complex.ext
      · simpa using h
      · simpa using hr.2.symm
    have hY0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    have H : E*X*E=0 := by
      calc
        _ = (F.conjTranspose*F)*X*(F.conjTranspose*F) := by rw [hFF]
        _ = F.conjTranspose*Y*F := by simp [Y,Matrix.mul_assoc]
        _ = _ := by rw [hY0,Matrix.mul_zero,Matrix.zero_mul]
    have H' := congrArg (fun A=>D*A*D) H
    change D*(E*X*E)*D=D*0*D at H'
    have hDE : D*E=1 := Matrix.mul_nonsing_inv D hD
    have hED : E*D=1 := Matrix.nonsing_inv_mul D hD
    rw [←Matrix.mul_assoc D (E*X) E,←Matrix.mul_assoc D E X,hDE,Matrix.one_mul,
      Matrix.mul_assoc X E D,hED,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at H'
    exact H'
  · intro h
    simp [Y,h]
end
end ClackyBlockExt


namespace ClackyBlockExt
open Matrix Polynomial
noncomputable section
theorem first (r k:ℕ) (C:Matrix (Fin r) (Fin k) ℂ) (X:Matrix (Fin k) (Fin k) ℂ)
    (hk:1≤k) (_hr:k≤r) (hX:X.IsHermitian) (hD:IsUnit (C.conjTranspose*C).det) :
    let Dc:=C.conjTranspose*C
    let P' : Matrix (Fin k) (Fin k) ℂ→Polynomial ℂ := fun Y=>
      let T':=Matrix.fromBlocks 0 C C.conjTranspose Y
      ((1:Matrix (Fin r⊕Fin k) (Fin r⊕Fin k) (Polynomial ℂ))+(Polynomial.X:Polynomial ℂ)•((T'*T').map Polynomial.C)).det
    (∀j:ℕ,2*k<j→(P' X).coeff j=0) ∧
    (∀j:ℕ,(P' (-X)).coeff j=(P' X).coeff j) ∧
    (P' X).coeff (2*k)=Dc.det^2 ∧
    (P' X).coeff (2*k-1)/(P' X).coeff (2*k)=
      2*Dc⁻¹.trace+(Dc⁻¹*X*Dc⁻¹*X).trace ∧
    (0≤((Dc⁻¹*X*Dc⁻¹*X).trace).re ∧ (((Dc⁻¹*X*Dc⁻¹*X).trace).re=0↔X=0)) := by
  let D:=C.conjTranspose*C
  have hM : IsUnit (M D X*M D X).det := by rw [M_det_sq]; exact hD.pow _
  let : Nonempty (Fin k⊕Fin k) := ⟨Sum.inl ⟨0,by omega⟩⟩
  have hcard : Fintype.card (Fin k⊕Fin k)=2*k := by simp; omega
  have H:=P_coeffs (M D X*M D X) hM
  rw [hcard,M_det_sq D X,M_trace_inv_sq D X hD] at H
  have hpos:=positivity C X hX hD
  dsimp only
  change (∀j:ℕ,2*k<j→(P (T C X*T C X)).coeff j=0) ∧
    (∀j:ℕ,(P (T C (-X)*T C (-X))).coeff j=(P (T C X*T C X)).coeff j) ∧
    (P (T C X*T C X)).coeff (2*k)=D.det^2 ∧
    (P (T C X*T C X)).coeff (2*k-1)/(P (T C X*T C X)).coeff (2*k)=
      2*D⁻¹.trace+(D⁻¹*X*D⁻¹*X).trace ∧ _
  rw [compression C X,compression C (-X),M_even D X]
  exact ⟨H.1,fun _=>rfl,H.2.1,H.2.2,hpos⟩
end
end ClackyBlockExt


namespace ClackyBlockExt
open Matrix Finset
noncomputable section
theorem equality_rank {A G:Type} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G] (site:A→G) :
    (Matrix.of fun p q:A=>if site p=site q then (1:ℝ) else 0).rank=(univ.image site).card := by
  classical
  let R : Finset G := univ.image site
  let U : Matrix A A ℝ := Matrix.of fun p q=>if site p=site q then 1 else 0
  let V : Matrix A R ℝ := Matrix.of fun p x=>if site p=x.val then 1 else 0
  have hs (p:A) : site p∈R := mem_image_of_mem _ (mem_univ _)
  let f : A→R := fun p=>⟨site p,hs p⟩
  have hUV : U=V*V.transpose := by
    ext p q
    change (if site p=site q then (1:ℝ) else 0)=∑ x:R,(if site p=x.val then 1 else 0)*(if site q=x.val then 1 else 0)
    have H : ∑ x:R,(if site p=x.val then (1:ℝ) else 0)*(if site q=x.val then 1 else 0) =
        ∑ x:R, if x=f p then (if site p=site q then 1 else 0) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases he:x=f p
      · subst x
        simp [f,eq_comm]
      · have hn:site p≠x.val := fun hh=>he (Subtype.ext hh.symm)
        simp [he,hn]
    rw [H]
    simp
  have hrep (x:R) : ∃p:A,site p=x.val := by
    obtain ⟨p,_,hp⟩:=mem_image.mp x.property
    exact ⟨p,hp⟩
  choose rep hrep using hrep
  have hsub : U.submatrix rep rep=(1:Matrix R R ℝ) := by
    ext x y
    change (if site (rep x)=site (rep y) then (1:ℝ) else 0)=_
    rw [hrep x,hrep y]
    by_cases h:x=y
    · subst y; simp
    · have hxy:x.val≠y.val:=fun h'=>h (Subtype.ext h')
      simp [h,hxy]
  have hl : Fintype.card R≤U.rank := by
    have H:=Matrix.rank_submatrix_le U rep rep
    rw [hsub,Matrix.rank_one] at H
    exact H
  have hu : U.rank≤Fintype.card R := by
    rw [hUV]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width V)
  change U.rank=R.card
  simpa using le_antisymm hu hl

theorem two_site (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (S:Finset G) :
    let g := (S.filter (fun a=>-a∈S)).card
    let site : Fin 2×S→G := fun p=>if p.1=0 then p.2.val else -p.2.val
    let U₀ : Matrix (Fin 2×S) (Fin 2×S) ℝ := Matrix.of fun p q=>if site p=site q then 1 else 0
    U₀.rank=2*S.card-g := by
  dsimp only
  let site : Fin 2×S→G := fun p=>if p.1=0 then p.2.val else -p.2.val
  change (Matrix.of fun p q:Fin 2×S=>if site p=site q then (1:ℝ) else 0).rank=_
  rw [equality_rank site]
  let T:=S.image (fun a=>-a)
  have hR : univ.image site=S∪T := by
    ext x
    simp only [mem_image,mem_univ,true_and,mem_union,T]
    constructor
    · rintro ⟨⟨i,a⟩,h⟩
      fin_cases i
      · left; simpa [site] using h ▸ a.property
      · right; exact ⟨a.val,a.property,by simpa [site] using h⟩
    · intro h
      rcases h with h | ⟨a,ha,rfl⟩
      · exact ⟨(0,⟨x,h⟩),by simp [site]⟩
      · exact ⟨(1,⟨a,ha⟩),by simp [site]⟩
  have hT : T.card=S.card := card_image_of_injective S neg_injective
  have hI : S∩T=S.filter (fun a=>-a∈S) := by
    ext a
    simp only [mem_inter,mem_filter,T,mem_image]
    constructor
    · rintro ⟨ha,b,hb,h⟩
      exact ⟨ha,by rw [←h,neg_neg]; exact hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,-a,hb,neg_neg _⟩
  rw [hR]
  have H:=card_union_add_card_inter S T
  rw [hT,hI] at H
  omega

theorem entropy (g n:ℕ) (_hn:1≤n) :
    (g:ℝ)*((n:ℝ)*Real.log 2-Real.log ((n+1:ℕ):ℝ))≤(g:ℝ)*Real.log (n.choose (n/2):ℝ) ∧
    (g:ℝ)*Real.log (n.choose (n/2):ℝ)≤(g:ℝ)*(n:ℝ)*Real.log 2 := by
  have hc : 0<n.choose (n/2) := Nat.choose_pos (by omega)
  have hcp : (0:ℝ)<n.choose (n/2):=by exact_mod_cast hc
  have hlo : 2^n≤(n+1)*n.choose (n/2) := by
    rw [←Nat.sum_range_choose]
    calc
      _ ≤ ∑ i∈range (n+1),n.choose (n/2) := sum_le_sum (fun i _=>Nat.choose_le_middle i n)
      _ = _ := by simp
  have hlo' : (2:ℝ)^n≤((n+1:ℕ):ℝ)*(n.choose (n/2):ℝ) := by exact_mod_cast hlo
  have hh := Real.log_le_log (by positivity : (0:ℝ)<2^n) hlo'
  rw [Real.log_pow,Real.log_mul (by positivity : ((n+1:ℕ):ℝ)≠0) hcp.ne'] at hh
  have hhi' : (n.choose (n/2):ℝ)≤(2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have hh2:=Real.log_le_log hcp hhi'
  rw [Real.log_pow] at hh2
  have hg : (0:ℝ)≤g:=by positivity
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hg,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh2 hg⟩
end
end ClackyBlockExt


theorem Conjectures.Goldbach.RoughBlockExteriorPowerAndTwoSiteRank : (by
  classical
  exact
    (∀ (r k : ℕ) (C : Matrix (Fin r) (Fin k) ℂ) (X : Matrix (Fin k) (Fin k) ℂ),
      1 ≤ k → k ≤ r → X.IsHermitian → IsUnit (C.conjTranspose * C).det →
      let Dc : Matrix (Fin k) (Fin k) ℂ := C.conjTranspose * C
      let P : Matrix (Fin k) (Fin k) ℂ → Polynomial ℂ := fun Y =>
        let T : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ :=
          Matrix.fromBlocks 0 C C.conjTranspose Y
        ((1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) (Polynomial ℂ)) +
          (Polynomial.X : Polynomial ℂ) • ((T * T).map Polynomial.C)).det
      (∀ j : ℕ, 2 * k < j → (P X).coeff j = 0) ∧
      (∀ j : ℕ, (P (-X)).coeff j = (P X).coeff j) ∧
      (P X).coeff (2 * k) = Dc.det ^ 2 ∧
      (P X).coeff (2 * k - 1) / (P X).coeff (2 * k) =
        2 * Dc⁻¹.trace + (Dc⁻¹ * X * Dc⁻¹ * X).trace ∧
      (0 ≤ ((Dc⁻¹ * X * Dc⁻¹ * X).trace).re ∧
        (((Dc⁻¹ * X * Dc⁻¹ * X).trace).re = 0 ↔ X = 0))) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G),
      let g : ℕ := (S.filter (fun a => -a ∈ S)).card
      let site : Fin 2 × S → G := fun p => if p.1 = 0 then (p.2 : G) else -(p.2 : G)
      let U₀ : Matrix (Fin 2 × S) (Fin 2 × S) ℝ :=
        Matrix.of fun p q => if site p = site q then (1 : ℝ) else 0
      U₀.rank = 2 * S.card - g ∧
      ∀ n : ℕ, 1 ≤ n →
        let Mn : ℝ := (g : ℝ) * Real.log ((Nat.choose n (n / 2) : ℕ) : ℝ)
        (g : ℝ) * ((n : ℝ) * Real.log 2 - Real.log ((n + 1 : ℕ) : ℝ)) ≤ Mn ∧
        Mn ≤ (g : ℝ) * (n : ℝ) * Real.log 2)) := by
  constructor
  · exact ClackyBlockExt.first
  · intro G hG hF hDec S
    exact ⟨ClackyBlockExt.two_site G S, fun n hn=>ClackyBlockExt.entropy (S.filter (fun a=>-a∈S)).card n hn⟩

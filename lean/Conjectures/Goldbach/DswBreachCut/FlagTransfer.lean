import Conjectures.Goldbach.DswBreachCut.Cusp.Unfolding
import Conjectures.Goldbach.DswBreachCut.Reflection.Basic
import Conjectures.Goldbach.DswBreachCut.Cusp.LeftGram

/- Flag -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

section
variable {R : Type} [CommRing R] {P Q x y z : R} {g h : Matrix (Fin 2) (Fin 2) R}

def path (g : Matrix (Fin 2) (Fin 2) R) (x y : R) :=
  g 0 0*y + g 0 1 - x*(g 1 0*y + g 1 1)

def Arrow (P : R) (g : Matrix (Fin 2) (Fin 2) R) (x y : R) := P ∣ path g x y

lemma stay (P x : R) : Arrow P 1 x x := by simp [Arrow,path]

lemma Arrow.rev (e : Arrow P g x y) : Arrow P g.adjugate y x := by
  have h : path g.adjugate y x = -path g x y := by
    simp [path,Matrix.adjugate_fin_two]
    ring
  rw [Arrow,h]
  exact dvd_neg.mpr e

lemma Arrow.comp (e : Arrow P g x y) (e' : Arrow P h y z) : Arrow P (g*h) x z := by
  have h : path (g*h) x z =
      (g 0 0-x*g 1 0)*path h y z + (h 1 0*z+h 1 1)*path g x y := by
    simp only [path,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [Arrow,h]
  exact dvd_add (dvd_mul_of_dvd_right e' _) (dvd_mul_of_dvd_right e _)

lemma Arrow.change {x' y' : R} (e : Arrow P g x y) (hx : P ∣ x'-x) (hy : P ∣ y'-y) :
    Arrow P g x' y' := by
  obtain ⟨w,hw⟩ := e
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨w+v*(g 0 0-x'*g 1 0)-u*(g 1 0*y+g 1 1),?_⟩
  unfold path at *
  linear_combination hw+(g 0 0-x'*g 1 0)*hv-(g 1 0*y+g 1 1)*hu

lemma Arrow.crt (h : IsCoprime P Q) : Arrow (P*Q) g x y ↔ Arrow P g x y ∧ Arrow Q g x y :=
  ⟨fun he => ⟨(dvd_mul_right P Q).trans he,(dvd_mul_left Q P).trans he⟩,fun he => h.mul_dvd he.1 he.2⟩

end

abbrev Mat (F : Type) := Matrix (Fin 2) (Fin 2) F

section
variable {I : Type} {L P Q : F[X]} {A : I → Mat (RatFunc F)} {U V : I → F[X]}
variable {i j k : I}

abbrev Pair (L P Q : F[X]) (A : I → Mat (RatFunc F)) (U V : I → F[X]) (i j : I) :=
  {g : Sg L (A i) (A j) // Arrow P g.val (U i) (U j) ∧ Arrow Q g.val (V i) (V j)}

variable (ha : ∀ i, IsUnit (A i).det)
include ha

def refl (L P Q : F[X]) (U V : I → F[X]) (i : I) : Pair L P Q A U V i i :=
  ⟨qone L (A i) (ha i),stay ..,stay ..⟩

def rev (g : Pair L P Q A U V i j) : Pair L P Q A U V j i :=
  ⟨qadj L (ha i) (ha j) g.val,g.2.1.rev,g.2.2.rev⟩

def comp (g : Pair L P Q A U V i j) (h : Pair L P Q A U V j k) :
    Pair L P Q A U V i k :=
  ⟨qmul L (ha j) g.val h.val,g.2.1.comp h.2.1,g.2.2.comp h.2.2⟩

lemma class_size (e : Pair L P Q A U V i j) :
    Nat.card (Pair L P Q A U V i j) = Nat.card (Pair L P Q A U V i i) := by
  symm
  apply Nat.card_congr
  refine ⟨fun g => comp ha g e,fun g => comp ha g (rev ha e),?_,?_⟩
  · intro g
    apply Subtype.ext
    apply Subtype.ext
    change g.val.val * e.val.val * e.val.val.adjugate = g.val.val
    rw [Matrix.mul_assoc,Matrix.mul_adjugate,e.val.2.1,one_smul,Matrix.mul_one]
  intro g
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val * e.val.val.adjugate * e.val.val = g.val.val
  rw [Matrix.mul_assoc,Matrix.adjugate_mul,e.val.2.1,one_smul,Matrix.mul_one]

lemma reverse_card (L P Q : F[X]) (U V : I → F[X]) (i j : I) :
    Nat.card (Pair L P Q A U V i j) = Nat.card (Pair L P Q A U V j i) := by
  apply Nat.card_congr
  refine ⟨rev ha,rev ha,?_,?_⟩ <;> intro g <;> apply Subtype.ext <;> apply Subtype.ext <;>
    change g.val.val.adjugate.adjugate = g.val.val <;>
    rw [Matrix.adjugate_adjugate',g.val.2.1,one_pow,one_smul]

end
end DswBreach.Flags
end
end

/- FlagLift -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

section
variable {R : Type} [CommRing R] {N L u v : R} {g m : Mat R}

def frame (N u : R) : Mat R := !![N,u;0,1]

lemma frame_det (N u : R) : (frame N u).det = N := by simp [frame,Matrix.det_fin_two]

def Across (N u v : R) (g m : Mat R) : Prop := frame N u * g = m * frame N v

def lower (g : Mat R) := g 1 0

lemma Across.lower_eq (h : Across N u v g m) : lower g = N*lower m := by
  have hh := congrArg (fun M : Mat R => M 1 0) h
  simpa [Matrix.mul_apply,Fin.sum_univ_two,frame,lower,mul_comm] using hh

lemma Across.path_eq (h : Across N u v g m) : path m u v = N*g 0 1 := by
  have h₁ := congrArg (fun M : Mat R => M 0 1) h
  have h₂ := congrArg (fun M : Mat R => M 1 1) h
  simp [Matrix.mul_apply,Fin.sum_univ_two,frame] at h₁ h₂
  unfold path
  linear_combination -h₁+u*h₂

lemma Across.arrow (h : Across N u v g m) : Arrow N m u v :=
  ⟨_,h.path_eq⟩

lemma lower_exists (u v : R) (h : N ∣ lower g) : ∃ m, Across N u v g m := by
  obtain ⟨s,hs⟩ := h
  refine ⟨!![g 0 0+u*s,N*g 0 1+u*g 1 1-(g 0 0+u*s)*v;s,g 1 1-s*v],?_⟩
  unfold Across frame
  unfold lower at hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hs] <;> ring

lemma Arrow.upper_exists (h : Arrow N m u v) : ∃ g, Across N u v g m := by
  obtain ⟨t,ht⟩ := h
  refine ⟨!![m 0 0-u*m 1 0,t;N*m 1 0,m 1 1+v*m 1 0],?_⟩
  unfold Across frame
  unfold path at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,← ht] <;> ring

variable [IsDomain R]

lemma Across.det (h : Across N u v g m) (hn : N ≠ 0) : g.det = m.det := by
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,frame_det,Matrix.det_mul,frame_det,mul_comm m.det] at he
  exact mul_left_cancel₀ hn he

lemma Across.level (h : Across N u v g m) (hn : N ≠ 0) : N*L ∣ g 1 0 ↔ L ∣ m 1 0 := by
  change N*L ∣ lower g ↔ L ∣ lower m
  rw [h.lower_eq,mul_dvd_mul_iff_left hn]

lemma Across.unique_m {m' : Mat R} (h : Across N u v g m) (h' : Across N u v g m')
    (hn : N ≠ 0) : m = m' := by
  have eq := congrArg (fun A : Mat R => A * (frame N v).adjugate)
    (Eq.trans (Eq.symm h) h')
  simp only [Matrix.mul_assoc,Matrix.mul_adjugate,frame_det,Matrix.mul_smul,
    Matrix.mul_one] at eq
  ext i j
  exact mul_left_cancel₀ hn (congrArg (fun A : Mat R => A i j) eq)

lemma Across.unique_g {g' : Mat R} (h : Across N u v g m) (h' : Across N u v g' m)
    (hn : N ≠ 0) : g = g' := by
  have eq := congrArg (fun A : Mat R => (frame N u).adjugate * A)
    (Eq.trans h (Eq.symm h'))
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,frame_det,Matrix.smul_mul,
    Matrix.one_mul] at eq
  ext i j
  exact mul_left_cancel₀ hn (congrArg (fun A : Mat R => A i j) eq)

end

section
variable {R : Type} [CommRing R] {P Q u u₁ u₂ v v₁ v₂ : R} {g : Mat R}

lemma pair_crt (h : IsCoprime P Q) (hu : P ∣ u₁-u) (hu' : Q ∣ u₂-u)
    (hv : P ∣ v₁-v) (hv' : Q ∣ v₂-v) :
    Arrow (P*Q) g u v ↔ Arrow P g u₁ v₁ ∧ Arrow Q g u₂ v₂ := by
  rw [Arrow.crt h]
  exact ⟨fun e => ⟨e.1.change hu hv,e.2.change hu' hv'⟩,
    fun e => ⟨e.1.change (dvd_sub_comm.mp hu) (dvd_sub_comm.mp hv),
      e.2.change (dvd_sub_comm.mp hu') (dvd_sub_comm.mp hv')⟩⟩

end
end DswBreach.Flags
end
end

/- FlagMatch -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

abbrev atInf (F : Type) [Field F] := Mat (RatFunc F)
abbrev mapF (M : Mat F[X]) := M.map (algebraMap F[X] (RatFunc F))

structure Adapted (N u : F[X]) (A B : atInf F) : Prop where
  src : IsUnit A.det
  tgt : IsUnit B.det
  near : qK (B⁻¹ * mapF (frame N u) * A)

variable {A B C D : atInf F} {N u v L P Q : F[X]}

lemma near_unit (h : Adapted N u A B) (hn : N ≠ 0) :
    IsUnit (B⁻¹ * mapF (frame N u) * A).det := by
  have he : (mapF (frame N u)).det = algebraMap F[X] (RatFunc F) N := by
    simp [mapF,frame,Matrix.det_fin_two]
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',he]
  exact (h.tgt.inv.mul (isUnit_iff_ne_zero.mpr (ed_rat_ne _ hn))).mul h.src

lemma near_eq {X Y : atInf F} (hx : qK X) (hy : qK Y) (hu : IsUnit X.det)
    (hv : IsUnit Y.det) (he : X*A = B*Y) : qK A ↔ qK B := by
  constructor
  · intro h
    have ht := qK_mul (qK_mul hx h) (qK_inv hy)
    rw [he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hv,Matrix.mul_one] at ht
    exact ht
  intro h
  have ht := qK_mul (qK_inv hx) (qK_mul h hy)
  rw [← he,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul] at ht
  exact ht

lemma Across.arch {g m : Mat F[X]} (e : Across N u v g m) (hn : N ≠ 0)
    (h : Adapted N u A B) (h' : Adapted N v C D) :
    qK (A⁻¹ * mapF g * C) ↔ qK (B⁻¹ * mapF m * D) := by
  refine near_eq h.near h'.near (near_unit h hn) (near_unit h' hn) ?_
  have hh := congrArg mapF e
  simp only [mapF,Matrix.map_mul] at hh
  simp only [mapF,Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left A _ h.src,
    Matrix.mul_nonsing_inv_cancel_left D _ h'.tgt,
    ← Matrix.mul_assoc _ (g.map _) _,hh,Matrix.mul_assoc]

lemma Across.sg {g m : Mat F[X]} (e : Across N u v g m) (hn : N ≠ 0)
    (h : Adapted N u A B) (h' : Adapted N v C D) :
    (g.det = 1 ∧ N*L ∣ g 1 0 ∧ qK (A⁻¹ * mapF g * C)) ↔
    (m.det = 1 ∧ L ∣ m 1 0 ∧ qK (B⁻¹ * mapF m * D)) := by
  rw [e.det hn,e.level hn,e.arch hn h h']

variable {I : Type} {T : I → atInf F} {U V : I → F[X]} {i j : I}

lemma card_eq (L : F[X]) (hc : IsCoprime P Q) (hn : P*Q ≠ 0)
    (h : Adapted (P*Q) u A (T i)) (h' : Adapted (P*Q) v C (T j))
    (hp : P ∣ U i-u) (hq : Q ∣ V i-u) (hp' : P ∣ U j-v) (hq' : Q ∣ V j-v) :
    Nat.card (Sg (P*Q*L) A C) = Nat.card (Pair L P Q T U V i j) := by
  have f (g : Sg (P*Q*L) A C) : ∃ m : Pair L P Q T U V i j, Across (P*Q) u v g.val m.val.val := by
    obtain ⟨m,hm⟩ := lower_exists u v (show P*Q ∣ lower g.val from (dvd_mul_right _ L).trans g.2.2.1)
    have ha := (pair_crt hc hp hq hp' hq').mp hm.arrow
    exact ⟨⟨⟨m,(hm.sg (L := L) hn h h').mp g.2⟩,ha⟩,hm⟩
  have r (m : Pair L P Q T U V i j) : ∃ g : Sg (P*Q*L) A C, Across (P*Q) u v g.val m.val.val := by
    obtain ⟨g,he⟩ := ((pair_crt hc hp hq hp' hq').mpr m.2).upper_exists
    exact ⟨⟨g,(he.sg (L := L) hn h h').mpr m.val.2⟩,he⟩
  choose f' hf using f
  choose r' hr using r
  apply Nat.card_congr
  refine ⟨f',r',fun g => ?_,fun m => ?_⟩
  · exact Subtype.ext ((hr (f' g)).unique_g (hf g) hn)
  exact Subtype.ext (Subtype.ext ((hf (r' m)).unique_m (hr m) hn))

end DswBreach.Flags
end
end

/- FlagDigits -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin
variable {N P Q : F[X]} {n z k f : ℕ}

lemma pp_inj (k : ℕ) : Function.Injective (PP k (1:F)) := by
  intro x y h
  funext i
  rw [← qb_PP_coeff_at k x i,h,qb_PP_coeff_at]

lemma pp_onto [Fintype F] (p : F[X]) (hp : p ∈ V F k) :
    ∃ x : Fin k → F, PP k 1 x = p := by
  let g : (Fin k → F) → V F k := fun x => ⟨_,PP_mem' k 1 x⟩
  have hi : Function.Injective g := fun _ _ h => pp_inj k (congrArg Subtype.val h)
  have he : Fintype.card (Fin k → F) = Fintype.card (V F k) := by
    rw [card_V,Fintype.card_fun,Fintype.card_fin]
  obtain ⟨x,hx⟩ := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,he⟩ |>.2 ⟨p,hp⟩
  exact ⟨x,congrArg Subtype.val hx⟩

lemma short_zero_of_dvd {p : F[X]} (_hn : N ≠ 0) (hd : N.natDegree = n)
    (h : p ∈ V F n) (e : N ∣ p) : p = 0 := by
  by_contra hp
  rw [mem_degreeLT,degree_eq_natDegree hp] at h
  have hl : p.natDegree < n := by exact_mod_cast h
  exact (not_lt_of_ge (hd ▸ natDegree_le_of_dvd e hp)) hl

lemma small_mod (h : N.Monic) (hd : N.natDegree = n) (T : F[X]) :
    Polynomial.modByMonic T N ∈ V F n := by
  rw [mem_degreeLT,← hd,← degree_eq_natDegree h.ne_zero]
  exact degree_modByMonic_lt T h

lemma pack_exists [Fintype F] (h : N.Monic) (hd : N.natDegree = n)
    (hf : f = n+k) (u : V F n) (v : Fin k → F) :
    ∃ y : Fin f → F, (u.val*X^k + PP k 1 v)*X^n-N*PP f 1 y ∈ V F n := by
  let t := (u.val*X^k + PP k 1 v)*X^n
  have hr : t - N*(t /ₘ N) ∈ V F n := by
    rw [← modByMonic_eq_sub_mul_div]
    exact small_mod h hd t
  have ht : t ∈ V F (n+f) := by
    rw [add_comm n f,hf]
    exact X_pow_mul_LT _ _ _ (Submodule.add_mem _ (X_pow_mul_LT _ _ _ u.property)
      (LT_mono (by omega) (PP_mem' k 1 v)))
  have hp : N*(t /ₘ N) ∈ V F (n+f) := by
    simpa using Submodule.sub_mem (V F (n+f)) ht (LT_mono (by omega) hr)
  obtain ⟨y,hy⟩ := pp_onto _ (LT_of_monic_mul N _ n f h hd hp)
  exact ⟨y,by rw [hy];exact hr⟩

lemma pack_inj (N : F[X]) (u u' : V F n) (v v' : Fin k → F) (y : Fin f → F)
    (h : (u.val*X^k + PP k 1 v)*X^n-N*PP f 1 y ∈ V F n)
    (h' : (u'.val*X^k + PP k 1 v')*X^n-N*PP f 1 y ∈ V F n) :
    u = u' ∧ v = v' := by
  have he := (V F n).sub_mem h h'
  rw [sub_sub_sub_cancel_right,← sub_mul] at he
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp (short_zero_of_dvd
    (pow_ne_zero n (X_ne_zero (R:=F))) (natDegree_X_pow n) he (dvd_mul_left _ _))).resolve_right
    (pow_ne_zero n X_ne_zero))
  have eq' : PP k 1 v' - PP k 1 v = (u.val-u'.val)*X^k := by linear_combination -eq
  have hv := sub_eq_zero.mp (short_zero_of_dvd (pow_ne_zero k X_ne_zero) (natDegree_X_pow k)
    ((V F k).sub_mem (PP_mem' k 1 v') (PP_mem' k 1 v)) (by rw [eq'];exact dvd_mul_left _ _))
  rw [hv] at eq
  exact ⟨Subtype.ext (mul_right_cancel₀ (pow_ne_zero k X_ne_zero) (add_right_cancel eq)),
    pp_inj k hv.symm⟩

lemma crt_pack (hp : P.Monic) (hq : Q.Monic) (hd : (P*Q).natDegree = n)
    (h : IsCoprime P Q) (x y : F[X]) : ∃ u : V F n, P ∣ x-u.val ∧ Q ∣ y-u.val := by
  obtain ⟨a,b,hab⟩ := h
  let t := y*a*P+x*b*Q
  refine ⟨⟨_,small_mod (hp.mul hq) hd t⟩,?_⟩
  change P ∣ x-Polynomial.modByMonic t (P*Q) ∧ Q ∣ y-Polynomial.modByMonic t (P*Q)
  rw [modByMonic_eq_sub_mul_div]
  constructor
  · refine ⟨a*(x-y)+Q*(t /ₘ (P*Q)),?_⟩
    unfold t
    linear_combination -x*hab
  refine ⟨b*(y-x)+P*(t /ₘ (P*Q)),?_⟩
  unfold t
  linear_combination -y*hab

end DswBreach.Flags
end
end

/- FlagArch -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin
variable {N P Q : F[X]} {n z k f : ℕ}

def residual (N e : F[X]) (n : ℕ) : atInf F :=
  !![algebraMap F[X] (RatFunc F) N * tt^n,algebraMap F[X] (RatFunc F) e * tt^n;0,1]

lemma small_residual (hm : N.Monic) (hd : N.natDegree = n)
    {e : F[X]} (he : e ∈ V F n) : qK (residual N e n) := by
  have hn := (mem_M_iff_sub_X_pow_mem_V F).mp (show N ∈ M F n from ⟨hm,hd⟩)
  have h₁ : qsm (algebraMap F[X] (RatFunc F) N * tt^n-1) := by
    have h := (ed_sm_iff (N-X^n) n).mpr hn
    rw [map_sub,sub_mul,map_pow,ed_ut] at h
    exact h
  have h₂ : qsm (algebraMap F[X] (RatFunc F) e * tt^n) := (ed_sm_iff e n).mpr he
  have h₀ : qsm (0 : RatFunc F) := Or.inl rfl
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply,residual,h₁,h₂,h₀]

lemma test_unit (k : ℕ) (v : Fin k → F) : IsUnit (test k (-1) v).det := by
  rw [ef_det_test]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ef_tt_ne)

lemma test_step (N u : F[X]) (hf : f = n+k) (v : Fin k → F) (y : Fin f → F) :
    mapF (frame N u) * test f (-1) y =
      test k (-1) v * residual N ((u*X^k + PP k 1 v)*X^n-N*PP f 1 y) n := by
  let a := algebraMap F[X] (RatFunc F)
  have h (i : ℕ) (x : Fin i → F) : a (C (-1))*xx i x = -(a (PP i 1 x) * tt^i) := by
    dsimp only [a]
    rw [ed_y_eq,ed_PP_neg,map_neg,neg_mul]
  have hh : tt^k * (a ((u*X^k + PP k 1 v)*X^n-N*PP f 1 y) * tt^n) =
      a u + a (PP k 1 v)*tt^k - a N * (a (PP f 1 y) * tt^f) := by
    have he₁ : a X ^ n * tt ^ n = 1 := ed_ut n
    have he₂ : a X ^ k * tt ^ k = 1 := ed_ut k
    have ht : (tt : RatFunc F)^f = tt^n*tt^k := by rw [hf,pow_add]
    rw [map_sub,map_mul,map_add,map_mul,map_pow,map_pow,map_mul,ht]
    linear_combination (a u*a X^k*tt^k + a (PP k 1 v)*tt^k)*he₁ + a u*he₂
  have ht : (tt : RatFunc F)^f = tt^n*tt^k := by rw [hf,pow_add]
  have hx (i : ℕ) (x : Fin i → F) : xx i x = algebraMap F[X] (RatFunc F) (PP i 1 x)*tt^i := by
    simpa [a] using h i x
  dsimp only [a] at hh
  simp only [map_sub,map_mul,map_add,map_pow,RatFunc.algebraMap_X,ht] at hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,mapF,frame,test,residual,hx,ht]
  · ring
  linear_combination -hh

lemma adapt_test (hm : N.Monic) (hd : N.natDegree = n) (hf : f = n+k)
    {u : F[X]} {v : Fin k → F} {y : Fin f → F}
    (he : (u*X^k + PP k 1 v)*X^n-N*PP f 1 y ∈ V F n) :
    Adapted N u (test f (-1) y) (test k (-1) v) := by
  refine ⟨test_unit _ _,test_unit _ _,?_⟩
  rw [Matrix.mul_assoc,test_step N u hf v y,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (test_unit _ _),Matrix.one_mul]
  exact small_residual hm hd he

end DswBreach.Flags
end
end

/- FlagGram -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

/- The decomposition into classes adapts CGU.psd_cs in Cusp.Unfolding
   by wuyichao71. Here each matrix must also transport two residue classes. -/
variable {I : Type} [Fintype I]

def total (L P Q : F[X]) (A : I → Mat (RatFunc F)) (U V : I → F[X]) (a : I → ℂ) :=
  ∑ i, ∑ j, (Nat.card (Pair L P Q A U V i j) : ℂ) * conj (a i) * a j

theorem positive (L P Q : F[X]) (A : I → Mat (RatFunc F)) (U V : I → F[X])
    (ha : ∀ i, IsUnit (A i).det) (a : I → ℂ) : ‖total L P Q A U V a‖ =
      (total L P Q A U V a).re := by
  let R : I → I → Prop := fun i j => Nonempty (Pair L P Q A U V i j)
  have Rrefl : ∀ i, R i i := fun i => ⟨refl ha L P Q U V i⟩
  have Rsymm : ∀ i j, R i j → R j i := fun _ _ h => h.elim (fun g => ⟨rev ha g⟩)
  have Rtrans : ∀ i j k, R i j → R j k → R i k := fun _ _ _ h h' =>
    h.elim fun g => h'.elim fun g' => ⟨comp ha g g'⟩
  let N : I → I → ℕ := fun i j => Nat.card (Pair L P Q A U V i j)
  have Nrel : ∀ i j, R i j → N i j = N i i := fun _ _ h => h.elim fun g => class_size ha g
  have Nnot : ∀ i j, ¬ R i j → N i j = 0 := by
    intro i j h
    exact Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))
  have Ndiag : ∀ i j, R i j → N j j = N i i := by
    intro i j h
    rw [← Nrel j i (Rsymm i j h),← Nrel i j h]
    exact reverse_card ha L P Q U V j i
  let cls : I → Finset (I) := fun x => Finset.univ.filter (fun l => R x l)
  let w : I → ℝ := fun l => (N l l : ℝ) / (cls l).card
  let e : I → I → ℝ := fun l x => if R l x then 1 else 0
  have hw : ∀ l, 0 ≤ w l := fun l => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have key : ∀ x y, (N x y : ℝ) = ∑ l, w l * e l x * e l y := by
    intro x y
    by_cases hxy : R x y
    · have hterm : ∀ l, w l * e l x * e l y =
          if R x l then (N x x : ℝ) / (cls x).card else 0 := by
        intro l
        by_cases hl : R x l
        · have hlx : R l x := Rsymm x l hl
          have hly : R l y := Rtrans l x y hlx hxy
          have hcls : cls l = cls x := by
            ext m
            simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => Rtrans x l m hl h, fun h => Rtrans l x m hlx h⟩
          simp only [e, w, ite_eq_left hlx, ite_eq_left hly, ite_eq_left hl, mul_one, hcls, Ndiag x l hl]
        · have hn : ¬ R l x := fun h => hl (Rsymm l x h)
          simp only [e, ite_eq_right hn, ite_eq_right hl, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, Nrel x y hxy]
      have hmem : x ∈ cls x := by simp [cls, Rrefl x]
      have hpos : ((cls x).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨x, hmem⟩).ne'
      change (N x x : ℝ) = ((cls x).card : ℝ) * ((N x x : ℝ) / (cls x).card)
      field_simp
    · rw [Nnot x y hxy]
      push_cast
      symm
      apply Finset.sum_eq_zero
      intro l _
      by_cases h1 : R l x
      · by_cases h2 : R l y
        · exact absurd (Rtrans x l y (Rsymm l x h1) h2) hxy
        · simp [e, h2]
      · simp [e, h1]
  have hco (x y : I) : (Nat.card (Pair L P Q A U V x y):ℂ) =
      ((∑ l, w l * e l x * e l y : ℝ) : ℂ) := by
    rw [← key x y]
    push_cast
    rfl
  have he : total L P Q A U V a = ((∑ l, w l * ‖∑ i, (e l i:ℂ) * a i‖^2 : ℝ) : ℂ) := by
    simp only [total,hco]
    rw [qexpand,Complex.ofReal_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_comm (conj _),Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg,Complex.ofReal_re]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

lemma nonneg (L P Q : F[X]) (A : I → Mat (RatFunc F)) (U V : I → F[X])
    (ha : ∀ i, IsUnit (A i).det) (a : I → ℂ) : 0 ≤ (total L P Q A U V a).re := by
  rw [← positive L P Q A U V ha]
  exact norm_nonneg _

end DswBreach.Flags
end
end

/- FlagPack -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin
variable {N P Q : F[X]} {n z k f : ℕ}

abbrev Slot (F : Type) [Field F] (z k : ℕ) := (Fin k → F) × V F z × V F z
def gate (x : Slot F z k) := test k (-1) x.1
def first (x : Slot F z k) := x.2.1.val
def second (x : Slot F z k) := x.2.2.val

structure Coding (P Q : F[X]) (z k f : ℕ) where
  idx : Slot F z k ≃ (Fin f → F)
  input : Slot F z k → V F (2*z)
  fst : ∀ i, P ∣ first i - (input i).val
  snd : ∀ i, Q ∣ second i - (input i).val
  err : ∀ i, ((input i).val*X^k+PP k 1 i.1)*X^(2*z)-(P*Q)*PP f 1 (idx i) ∈ V F (2*z)

lemma flag_inj {u : F[X]} {p q : V F z} (h : P ∈ M F z)
    (hp : P ∣ p.val-u) (hq : P ∣ q.val-u) : p = q := by
  have hs := dvd_sub hp hq
  rw [sub_sub_sub_cancel_right] at hs
  exact Subtype.ext (sub_eq_zero.mp (short_zero_of_dvd h.1.ne_zero h.2
    ((V F z).sub_mem p.property q.property) hs))

lemma prod_deg (hp : P ∈ M F z) (hq : Q ∈ M F z) : (P*Q).natDegree = 2*z := by
  rw [hp.1.natDegree_mul hq.1,hp.2,hq.2,two_mul]

theorem coding [Fintype F] (hp : P ∈ M F z) (hq : Q ∈ M F z)
    (hc : IsCoprime P Q) (hf : f = 2*z+k) : Nonempty (Coding P Q z k f) := by
  have hd := prod_deg hp hq
  choose U h₁ h₂ using (fun i : Slot F z k =>
    crt_pack hp.1 hq.1 hd hc (first i) (second i))
  choose y hy using (fun i => pack_exists (hp.1.mul hq.1) hd hf (U i) i.1)
  have hi : Function.Injective y := by
    intro i j he
    have h := hy i
    rw [he] at h
    obtain ⟨hu,hv⟩ := pack_inj _ _ _ _ _ _ h (hy j)
    have r := h₁ i
    have s := h₂ i
    rw [hu] at r s
    exact Prod.ext hv (Prod.ext (flag_inj hp r (h₁ j)) (flag_inj hq s (h₂ j)))
  have he : Fintype.card (Slot F z k) = Fintype.card (Fin f → F) := by
    simp only [Slot,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,card_V,hf,two_mul,pow_add]
    ring
  exact ⟨⟨Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,he⟩),
    U,h₁,h₂,hy⟩⟩

lemma Coding.card (c : Coding P Q z k f) (hp : P ∈ M F z) (hq : Q ∈ M F z)
    (hc : IsCoprime P Q) (hf : f = 2*z+k) (L : F[X]) (i j : Slot F z k) :
    Nat.card (Sg (P*Q*L) (test f (-1) (c.idx i)) (test f (-1) (c.idx j))) =
      Nat.card (Pair L P Q gate first second i j) := by
  have ha (i : Slot F z k) :
      Adapted (P*Q) (c.input i).val (test f (-1) (c.idx i)) (gate i) :=
    adapt_test (hp.1.mul hq.1) (prod_deg hp hq) hf (c.err i)
  exact card_eq L hc (mul_ne_zero hp.1.ne_zero hq.1.ne_zero) (ha i) (ha j)
    (c.fst i) (c.snd i) (c.fst j) (c.snd j)

end DswBreach.Flags
end
end

/- FlagBase -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin FruitG1.Cusp FruitG1.LeftGram
variable [Fintype F] {N P Q : F[X]} {z k f : ℕ}

def joint (L P Q : F[X]) (a : Slot F z k → ℂ) :=
  total L P Q gate first second a

theorem positive_joint (L P Q : F[X]) (a : Slot F z k → ℂ) :
    ‖joint L P Q a‖ = (joint L P Q a).re :=
  positive L P Q gate first second (fun _ => test_unit ..) a

lemma Coding.equality (c : Coding P Q z k f) (hp : P ∈ M F z) (hq : Q ∈ M F z)
    (hc : IsCoprime P Q) (hf : f = 2*z+k) (L : F[X]) (a : (Fin f → F) → ℂ)
    (b : Slot F z k → ℂ) (h : ∀ i, a (c.idx i) = b i) :
    leftGram (P*Q*L) a = joint L P Q b := by
  rw [leftGram,← Equiv.sum_comp c.idx]
  unfold joint total
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp c.idx]
  exact sum_congr rfl fun j _ => by rw [c.card hp hq hc hf,h,h]

abbrev Base (L : F[X]) (s t : Fin k → F) :=
  Sg L (test k (-1) s) (test k (-1) t)

theorem finite_base (L : F[X]) (s t : Fin k → F) : Finite (Base L s t) := by
  let f : Base L s t → V F k := fun g => ⟨-g.val 1 0,(sg_prop g).2.2.1⟩
  have hi : Function.Injective f := fun a b e => sg_unique a b (congrArg Subtype.val e)
  exact Finite.of_injective f hi

def inbound (L : F[X]) (s t : Fin k → F) : Finset (Base L s t) :=
  let := finite_base L s t
  let := Fintype.ofFinite (Base L s t)
  univ

lemma card_pair (L P Q : F[X]) (s t : Fin k → F) (x y : V F z × V F z) :
    (Nat.card (Pair L P Q gate first second (s,x) (t,y)):ℂ) =
      ∑ g ∈ inbound L s t, if Arrow P g.val x.1.val y.1.val ∧ Arrow Q g.val x.2.val y.2.val
        then (1:ℂ) else 0 := by
  let := finite_base L s t
  let := Fintype.ofFinite (Base L s t)
  let r : Base L s t → Prop := fun g =>
    Arrow P g.val x.1.val y.1.val ∧ Arrow Q g.val x.2.val y.2.val
  change (Nat.card {g : Base L s t // r g}:ℂ) = ∑ g : Base L s t, if r g then (1:ℂ) else 0
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

def matrix (P Q : F[X]) (g : Mat F[X]) (a b : (V F z × V F z) → ℂ) :=
  ∑ x, ∑ y, if Arrow P g x.1.val y.1.val ∧ Arrow Q g x.2.val y.2.val
    then conj (a x) * b y else 0

lemma joint_expand (L P Q : F[X]) (a : Slot F z k → ℂ) :
    joint L P Q a = ∑ s, ∑ t, ∑ g ∈ inbound L s t,
      matrix P Q g.val (fun x => a (s,x)) (fun y => a (t,y)) := by
  unfold joint total
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Fin k → F) (α₂ := V F z × V F z)]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [matrix,card_pair,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s := inbound L s t)]
  exact sum_congr rfl fun x _ => sum_comm

end DswBreach.Flags
end
end

/- FlagPhase -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

lemma low_zero {e : F[X]} (hm : N.Monic) (hn : N.natDegree = k+1)
    (he : e ∈ V F k) : residueChar F ψ N e = 1 := by
  have hl : e.degree < N.degree := by
    rw [degree_eq_natDegree hm.ne_zero,hn]
    exact mem_degreeLT.mp (LT_mono (Nat.le_succ k) he)
  simp only [residueChar,residueCoeff,(modByMonic_eq_self_iff hm).mpr hl,hn,
    Nat.add_sub_cancel,coeff_eq_zero_of_degree_lt (mem_degreeLT.mp he),ψ.map_zero_eq_one]

lemma delta_lt (hp : P ∈ M F z) (hq : Q ∈ M F z) (t u : V F H) :
    delta P Q t.val u.val ∈ V F (z+H) := by
  have h (p : F[X]) (hp : p ∈ M F z) : p ∈ V F (z+1) := by
    rw [mem_degreeLT,degree_eq_natDegree hp.1.ne_zero,hp.2]
    exact_mod_cast Nat.lt_succ_self z
  rw [delta,mul_comm t.val,mul_comm u.val]
  exact (V F _).sub_mem (mul_mem_LT _ _ _ _ (h Q hq) t.property)
    (mul_mem_LT _ _ _ _ (h P hp) u.property)

lemma times_short {d e : ℕ} (hd : 1 ≤ d) (ha : a ∈ V F d)
    (hx : x ∈ V F e) : a*x ∈ V F (d-1+e) := by
  exact mul_mem_LT a x _ _ (by rwa [Nat.sub_add_cancel hd]) hx

lemma noise_zero {δ e : F[X]} (hm : N.Monic) (hn : N.natDegree = 2*z)
    (hd : D.Monic) (hr : D.natDegree = r) (ht : r < b) (hh : 0 < H)
    (h : f+2*r+1 = z+H+b) (ha : a ∈ V F (b-r))
    (hδ : δ ∈ V F (z+H)) (he : e ∈ V F (2*z)) :
    residueChar F ψ (N*(D*X^f)) (δ*a*e) = 1 := by
  have h1 := times_short (by omega) ha he
  have h2 := times_short (by omega) hδ h1
  rw [mul_assoc]
  apply low_zero (k := 2*z+(r+f)-1) (hm.mul (hd.mul (monic_X_pow f))) _ (LT_mono (by omega) h2)
  rw [hm.natDegree_mul (hd.mul (monic_X_pow f)),hd.natDegree_mul (monic_X_pow f),hn,hr,
    natDegree_X_pow]
  omega


lemma phase_tail (hm : N.Monic) (hn : N.natDegree = 2*z)
    (hd : D.Monic) (hr : D.natDegree = r) (ht : r < b) (hh : 0 < H)
    (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k)
    (ha : a ∈ V F (b-r)) {δ : F[X]} (hδ : δ ∈ V F (z+H))
    (u l₀ : F[X]) (v : Fin k → F) (y : Fin f → F)
    (he : (u*X^k+PP k 1 v)*X^(2*z)-N*PP f 1 y ∈ V F (2*z)) :
    residueChar F ψ (N*(D*X^k)) (δ*((a*u+N*l₀)*X^k + a*PP k 1 v)) =
      residueChar F ψ (D*X^f) (δ*(a*PP f 1 y+l₀*X^f)) := by
  let e := (u*X^k+PP k 1 v)*X^(2*z)-N*PP f 1 y
  have eq : X^(2*z)*(N*(D*X^k)) = N*(D*X^f) := by rw [hf,pow_add];ring
  have eh : X^(2*z)*(δ*((a*u+N*l₀)*X^k + a*PP k 1 v)) =
      δ*a*e + N*(δ*(a*PP f 1 y+l₀*X^f)) := by
    have hf' : (X:F[X])^f = X^(2*z)*X^k := by rw [hf,pow_add]
    unfold e
    rw [hf']
    ring
  rw [← char_scale ψ (monic_X_pow (2*z)) (hm.mul (hd.mul (monic_X_pow k))),eq,eh,
    residueChar_add,noise_zero hm hn hd hr ht hh h ha hδ he,one_mul,
    char_scale ψ hm (hd.mul (monic_X_pow f))]

end DswBreach.Flags
end
end

/- FlagMark -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

def crtValue (P D v w : F[X]) :=
  if h : ∃ x, P ∣ x-v ∧ D ∣ x-w then h.choose else 0

lemma crtValue_spec (hc : IsCoprime P D) (v w : F[X]) :
    P ∣ crtValue P D v w-v ∧ D ∣ crtValue P D v w-w := by
  obtain ⟨a,b,he⟩ := hc
  have h : ∃ x, P ∣ x-v ∧ D ∣ x-w := by
    refine ⟨a*P*w+b*D*v,⟨a*(w-v),?_⟩,⟨b*(v-w),?_⟩⟩
    · linear_combination v*he
    linear_combination w*he
  rw [crtValue,dite_eq_left h]
  exact h.choose_spec

lemma crt_value (hc : IsCoprime P D) {v w z : F[X]} (hp : P ∣ v-z) (hd : D ∣ w-z) :
    P*D ∣ crtValue P D v w - z := by
  obtain ⟨h₁,h₂⟩ := crtValue_spec hc v w
  exact hc.mul_dvd (by simpa using dvd_add h₁ hp) (by simpa using dvd_add h₂ hd)

def place (P D a μ x : F[X]) (s : Fin k → F) :=
  crtValue P D (a*x) μ * X^k + a * PP k 1 s

def phase (ψ : AddChar F ℂ) (P D a μ x t : F[X]) (s : Fin k → F) :=
  residueChar F ψ (P*(D*X^k)) (place P D a μ x s*t)

lemma phase_replace (ψ : AddChar F ℂ) (hp : P.Monic) (hd : D.Monic) (hc : IsCoprime P D)
    {u b μ : F[X]} (hx : P ∣ x-u) (hz : P ∣ b-a*u) (hw : D ∣ μ-b)
    (t : F[X]) (s : Fin k → F) :
    phase ψ P D a μ x t s =
      residueChar F ψ (P*(D*X^k)) ((b*X^k + a*PP k 1 s)*t) := by
  have h : P ∣ a*x-b := by
    rw [show a*x-b = a*(x-u)-(b-a*u) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) hz
  obtain ⟨c,he⟩ := crt_value hc h hw
  apply residueChar_eq_of_dvd_sub ψ (hp.mul (hd.mul (monic_X_pow _)))
  refine ⟨c*t,?_⟩
  unfold place
  linear_combination X^k*t*he

variable [Fintype F]

lemma pair_char (ψ : AddChar F ℂ) (hp : P.Monic) (hq : Q.Monic) (hd : D.Monic)
    (v t t' : F[X]) :
    residueChar F ψ (P*(D*X^k)) (v*t) * conj (residueChar F ψ (Q*(D*X^k)) (v*t')) =
      residueChar F ψ (P*Q*(D*X^k)) (delta P Q t t'*v) := by
  rw [conj_residueChar,← char_scale ψ hq (hp.mul (hd.mul (monic_X_pow k))),
    ← char_scale ψ hp (hq.mul (hd.mul (monic_X_pow k))),
    ← mul_assoc Q P,mul_comm Q P,← mul_assoc P Q,← residueChar_add]
  congr 1
  unfold delta
  ring

end DswBreach.Flags
end
end

/- FlagPush -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable [Fintype F]

lemma residue_bij (hd : D.Monic) (hr : D.natDegree = r) (hc : IsCoprime N D)
    (a : F[X]) : ∃ e : V F r ≃ V F r, ∀ v, D ∣ (e v).val-(a+N*v.val) := by
  let g : V F r → V F r := fun v => ⟨_,small_mod hd hr (a+N*v.val)⟩
  have he (v) : D ∣ (g v).val-(a+N*v.val) := dvd_modByMonic_sub _ _
  have hi : Function.Injective g := by
    intro v w h
    have hh := dvd_sub (he w) (he v)
    rw [h,sub_sub_sub_cancel_left,add_sub_add_left_eq_sub,← mul_sub] at hh
    exact Subtype.ext (sub_eq_zero.mp (short_zero_of_dvd hd.ne_zero hr
      ((V F r).sub_mem v.property w.property) (hc.symm.dvd_of_dvd_mul_left hh)))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),he⟩

lemma phase_pair (hp : P ∈ M F z) (hq : Q ∈ M F z) (hd : D.Monic)
    (hc : IsCoprime (P*Q) D) (hr : D.natDegree = r) (ht : r < b)
    (hh : 0 < H) (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (ha : a ∈ V F (b-r))
    {u μ l : F[X]} (hw : D ∣ μ-(a*u+P*Q*l)) (hx : P ∣ x-u) (hy : Q ∣ y-u)
    (v : Fin k → F) (w : Fin f → F) (t t' : V F H)
    (he : (u*X^k+PP k 1 v)*X^(2*z)-P*Q*PP f 1 w ∈ V F (2*z)) :
    phase ψ P D a μ x t.val v * conj (phase ψ Q D a μ y t'.val v) =
      residueChar F ψ (D*X^f)
        (delta P Q t.val t'.val * (a*PP f 1 w + l*X^f)) := by
  have e₁ : P ∣ a*u+P*Q*l-a*u := by rw [add_sub_cancel_left,mul_assoc];exact dvd_mul_right _ _
  have e₂ : Q ∣ a*u+P*Q*l-a*u := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [phase_replace ψ hp.1 hd (hc.of_isCoprime_of_dvd_left (dvd_mul_right _ _)) hx e₁ hw,
    phase_replace ψ hq.1 hd (hc.of_isCoprime_of_dvd_left (dvd_mul_left _ _)) hy e₂ hw,
    pair_char ψ hp.1 hq.1 hd]
  exact phase_tail (hp.1.mul hq.1) (prod_deg hp hq) hd hr ht hh h hf ha
    (delta_lt hp hq t t') u l v w he

end DswBreach.Flags
end
end

/- FlagLocal -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable [Fintype F]

def single (ψ : AddChar F ℂ) (H : ℕ) (P D a μ x : F[X]) (s : Fin k → F) :=
  ∑ t ∈ frequencies F H, ψ (-(t.val.coeff (H-1))) * phase ψ P D a μ x t.val s

lemma single_mark (hp : P.Monic) (hd : D.Monic) (hψ : ψ ≠ 1)
    (hh : 0 < H) (h : H ≤ (P*(D*X^k)).natDegree) (a μ x : F[X]) (s : Fin k → F) :
    single ψ H P D a μ x s =
      (if Mark (P*(D*X^k)) H (place P D a μ x s) then (Fintype.card F:ℂ)^H else 0) - 1 := by
  have hf : frequencies F H = univ.erase 0 := by ext t;simp [frequencies]
  rw [single,hf,← mark_sum hψ (hp.mul (hd.mul (monic_X_pow k))) hh h]
  unfold phase
  rw [← add_sum_erase _ _ (mem_univ (0:V F H))]
  simp [residueChar_zero]

lemma product_expansion (ψ : AddChar F ℂ) (H : ℕ) (P Q D a μ x y : F[X]) (s : Fin k → F) :
    single ψ H P D a μ x s * conj (single ψ H Q D a μ y s) =
      ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
        (phase ψ P D a μ x t.val s * conj (phase ψ Q D a μ y t'.val s)) := by
  rw [single,single,map_sum,sum_mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  rw [map_mul,signs]
  ring

lemma pair_residue (hψ : ψ ≠ 1) (hp : P ∈ M F z) (hq : Q ∈ M F z) (hd : D.Monic)
    (hc : IsCoprime (P*Q) D) (hr : D.natDegree = r) (ht : r < b)
    (hh : 0 < H) (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (ha : a ∈ V F (b-r)) {u : F[X]} (hx : P ∣ x-u) (hy : Q ∣ y-u)
    (v : Fin k → F) (w : Fin f → F)
    (he : (u*X^k+PP k 1 v)*X^(2*z)-P*Q*PP f 1 w ∈ V F (2*z)) (t t' : V F H) :
    (∑ μ : V F r, phase ψ P D a μ.val x t.val v * conj (phase ψ Q D a μ.val y t'.val v)) =
      (Fintype.card F:ℂ)^r *
        (if D ∣ delta P Q t.val t'.val then evalHead ψ (a*(delta P Q t.val t'.val/D)) w else 0) := by
  obtain ⟨e,he'⟩ := residue_bij hd hr hc (a*u)
  have hf' := hf₀
  rw [← Equiv.sum_comp e,lift_divisor hψ hd hr hf']
  exact sum_congr rfl fun l _ => phase_pair hp hq hd hc hr ht hh h hf ha (he' l) hx hy v w t t' he


theorem pair_single (hψ : ψ ≠ 1) (hp : P ∈ M F z) (hq : Q ∈ M F z) (hd : D.Monic)
    (hc : IsCoprime (P*Q) D) (hr : D.natDegree = r) (ht : r < b)
    (hh : 0 < H) (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (ha : a ∈ V F (b-r)) {u : F[X]} (hx : P ∣ x-u) (hy : Q ∣ y-u)
    (v : Fin k → F) (w : Fin f → F)
    (he : (u*X^k+PP k 1 v)*X^(2*z)-P*Q*PP f 1 w ∈ V F (2*z)) :
    (∑ μ : V F r, single ψ H P D a μ.val x v * conj (single ψ H Q D a μ.val y v)) =
      (Fintype.card F:ℂ)^r * ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
        if D ∣ delta P Q t.val t'.val then
          signs ψ t t' * evalHead ψ (a*(delta P Q t.val t'.val/D)) w else 0 := by
  simp only [product_expansion]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t' _ => ?_
  rw [← mul_sum,pair_residue hψ hp hq hd hc hr ht hh h hf hf₀ ha hx hy v w he t t']
  split <;> ring

end DswBreach.Flags
end
end

/- FlagProduct -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin
variable [Fintype F] {z k : ℕ}

def part (P : F[X]) (g : Mat F[X]) (a b : V F z → ℂ) : ℂ :=
  ∑ x, ∑ y, if Arrow P g x.val y.val then conj (a x)*b y else 0

lemma factor4 {X : Type} [Fintype X] (f h : X → X → ℂ) :
    (∑ x, ∑ y, ∑ z, ∑ w, f x z * h y w) =
      (∑ x, ∑ z, f x z) * ∑ y, ∑ w, h y w := by
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_comm

lemma flip_four {X Y : Type} (S : Finset X) (T : Finset Y) (f : X → X → Y → Y → ℂ) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ T, ∑ w ∈ T, f x y z w) =
    ∑ z ∈ T, ∑ w ∈ T, ∑ x ∈ S, ∑ y ∈ S, f x y z w := by
  rw [← sum_product']
  simp_rw [← sum_product' (s := T) (t := T)]
  rw [sum_comm]
  simp only [sum_product]

lemma part_product (P Q : F[X]) (g : Mat F[X]) (a b c d : V F z → ℂ) (u v : ℝ) :
    matrix P Q g (fun x => u * a x.1 * conj (c x.2)) (fun y => v * b y.1 * conj (d y.2)) =
      (u*v:ℝ) * part P g a b * conj (part Q g c d) := by
  unfold matrix part
  simp only [Fintype.sum_prod_type,map_sum,apply_ite (starRingEnd ℂ),map_zero]
  rw [mul_assoc,← factor4,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hp : Arrow P g x.val z.val <;> by_cases hq : Arrow Q g y.val w.val <;>
    simp [hp,hq]
  ring

variable {I : Type}

lemma expand_matrix (P Q : F[X]) (g : Mat F[X]) (S : Finset I)
    (a b : I → V F z × V F z → ℂ) :
    matrix P Q g (fun x => ∑ i ∈ S, a i x) (fun x => ∑ j ∈ S, b j x) =
      ∑ i ∈ S, ∑ j ∈ S, matrix P Q g (a i) (b j) := by
  have h (x y : V F z × V F z) :
      (if Arrow P g x.1.val y.1.val ∧ Arrow Q g x.2.val y.2.val
        then conj (∑ i ∈ S, a i x) * (∑ j ∈ S, b j y) else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if Arrow P g x.1.val y.1.val ∧ Arrow Q g x.2.val y.2.val
        then conj (a i x) * b j y else 0 := by
    by_cases he : Arrow P g x.1.val y.1.val ∧ Arrow Q g x.2.val y.2.val <;>
      simp [he,map_sum,sum_mul,mul_sum]
    exact sum_comm
  simp only [matrix,h]
  rw [flip_four]

def tensor (S : Finset I) (u : I → ℝ) (a b : I → V F z → ℂ) (x : V F z × V F z) :=
  ∑ i ∈ S, u i * a i x.1 * conj (b i x.2)

lemma pair_product (P Q : F[X]) (g : Mat F[X]) (S : Finset I) (u : I → ℝ)
    (a b c d : I → V F z → ℂ) :
    matrix P Q g (tensor S u a c) (tensor S u b d) =
      ∑ i ∈ S, ∑ j ∈ S, (u i*u j:ℝ) * part P g (a i) (b j) * conj (part Q g (c i) (d j)) := by
  unfold tensor
  rw [expand_matrix P Q g S (fun i x => u i * a i x.1 * conj (c i x.2))
    (fun j y => u j * b j y.1 * conj (d j y.2))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    part_product P Q g (a i) (b j) (c i) (d j) (u i) (u j)

lemma complete_pairs (g : Mat F[X]) (S : Finset I) (u : I → ℝ)
    (a b : F[X] → I → V F z → ℂ) (T : Finset F[X]) :
    (∑ P ∈ T, ∑ Q ∈ T, matrix P Q g (tensor S u (a P) (a Q)) (tensor S u (b P) (b Q))) =
      ((∑ i ∈ S, ∑ j ∈ S, u i * u j * ‖∑ P ∈ T, part P g (a P i) (b P j)‖^2 : ℝ):ℂ) := by
  simp only [pair_product,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [flip_four]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Complex.mul_conj']
  rw [map_sum,sum_mul_sum]
  simp only [mul_sum,mul_assoc]

end DswBreach.Flags
end
end

/- FlagUpper -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin FruitG1.Cusp
variable [Fintype F] {z k f : ℕ} {I : Type}

def vectors (S : Finset I) (u : I → ℝ) (a : F[X] → (Fin k → F) → I → V F z → ℂ)
    (P Q : F[X]) (x : Slot F z k) := tensor S u (a P x.1) (a Q x.1) x.2

def score (L : F[X]) (T : Finset F[X]) (S : Finset I) (u : I → ℝ)
    (a : F[X] → (Fin k → F) → I → V F z → ℂ) : ℝ :=
  ∑ s, ∑ t, ∑ g ∈ inbound L s t, ∑ i ∈ S, ∑ j ∈ S,
    u i * u j * ‖∑ P ∈ T, part P g.val (a P s i) (a P t j)‖^2

lemma move_sum {D : Type} [AddCommMonoid D]
    (L : F[X]) (T : Finset F[X]) (f : F[X] → F[X] → ∀ s t : Fin k → F, Base L s t → D) :
    (∑ P ∈ T, ∑ Q ∈ T, ∑ s, ∑ t, ∑ g ∈ inbound L s t, f P Q s t g) =
      ∑ s, ∑ t, ∑ g ∈ inbound L s t, ∑ P ∈ T, ∑ Q ∈ T, f P Q s t g := by
  rw [← sum_product',sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp only [sum_product]

theorem gram_sum (L : F[X]) (T : Finset F[X]) (S : Finset I) (u : I → ℝ)
    (a : F[X] → (Fin k → F) → I → V F z → ℂ) :
    (∑ P ∈ T, ∑ Q ∈ T, ‖joint L P Q (vectors S u a P Q)‖) = score L T S u a := by
  simp only [positive_joint,← Complex.re_sum]
  simp only [joint_expand]
  rw [move_sum (k := k) L T (fun P Q s t g =>
    matrix P Q g.val (fun x => vectors S u a P Q (s,x)) (fun y => vectors S u a P Q (t,y)))]
  simp only [score,Complex.re_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl fun g _ => ?_
  simp only [← Complex.re_sum]
  exact congrArg Complex.re (complete_pairs g.val S u (fun P => a P s) (fun P => a P t) T)
    |>.trans (Complex.ofReal_re _)

theorem complete_upper (L : F[X]) (T : Finset F[X]) (S : Finset I) (u : I → ℝ)
    (a : F[X] → (Fin k → F) → I → V F z → ℂ) (E : Finset (F[X] × F[X]))
    (w : F[X] × F[X] → (Fin f → F) → ℂ) (hf : f = 2*z+k) (hE : E ⊆ T ×ˢ T)
    (hm : ∀ p ∈ E, p.1 ∈ M F z ∧ p.2 ∈ M F z ∧ IsCoprime p.1 p.2)
    (hw : ∀ p ∈ E, ∀ c : Coding p.1 p.2 z k f,
      ∀ i, w p (c.idx i) = vectors S u a p.1 p.2 i) :
    (∑ p ∈ E, ‖leftGram (p.1*p.2*L) (w p)‖) ≤ score L T S u a := by
  rw [← gram_sum,← sum_product']
  refine le_trans (b := ∑ p ∈ E, ‖joint L p.1 p.2 (vectors S u a p.1 p.2)‖) ?_
    (sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => norm_nonneg _)
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  obtain ⟨h₁,h₂,hc⟩ := hm p hp
  obtain ⟨c⟩ := coding h₁ h₂ hc hf
  exact congrArg (fun z : ℂ => ‖z‖) (c.equality h₁ h₂ hc hf _ _ _ (hw p hp c))

end DswBreach.Flags
end
end

/- FlagTransfer -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable [Fintype F]

def testSet (F : Type) [Field F] [Fintype F] (b r : ℕ) :=
  frequencies F (b-r) ×ˢ (univ : Finset (V F r))

def scalar (F : Type) [Field F] [Fintype F] (b r : ℕ)
    (_ : V F (b-r) × V F r) := ((Fintype.card F:ℝ)^r)⁻¹

def signal (ψ : AddChar F ℂ) (D : F[X]) (b r H : ℕ) (P : F[X]) (s : Fin k → F)
    (i : V F (b-r) × V F r) (x : V F z) :=
  single ψ H P D i.1.val i.2.val x.val s

lemma splits (hψ : ψ ≠ 1) (hp : P ∈ M F z) (hq : Q ∈ M F z) (hd : D.Monic)
    (hc : IsCoprime (P*Q) D) (hr : D.natDegree = r) (ht : r < b)
    (hh : 0 < H) (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (c : Coding P Q z k f) (i : Slot F z k) :
    weight ψ P Q D H b f (c.idx i) =
      vectors (testSet F b r) (scalar F b r) (signal ψ D b r H) P Q i := by
  rw [weight,hr,vectors,tensor,testSet,sum_product]
  refine sum_congr rfl fun a _ => ?_
  simp only [signal,scalar,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,
    mul_assoc,← mul_sum]
  have e := pair_single hψ hp hq hd hc hr ht hh h hf hf₀ a.property (c.fst i) (c.snd i)
    i.1 (c.idx i) (c.err i)
  unfold first second at e
  rw [e,inv_mul_cancel_left₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

theorem weight_bound (hψ : ψ ≠ 1) (hd : D.Monic) (hr : D.natDegree = r) (ht : r < b)
    (hh : 0 < H) (h : f+2*r+1 = z+H+b) (hf : f = 2*z+k) (hf₀ : 0 < f)
    (L : F[X]) (T : Finset F[X]) (E : Finset (F[X] × F[X])) (hE : E ⊆ T ×ˢ T)
    (hm : ∀ p ∈ E, p.1 ∈ M F z ∧ p.2 ∈ M F z ∧ IsCoprime p.1 p.2 ∧ IsCoprime (p.1*p.2) D) :
    (∑ p ∈ E, ‖leftGram (p.1*p.2*L) (weight ψ p.1 p.2 D H b f)‖) ≤
      score (z := z) (k := k) L T (testSet F b r) (scalar F b r) (signal ψ D b r H) := by
  refine complete_upper L T _ _ _ E (fun p => weight ψ p.1 p.2 D H b f) hf hE ?_ ?_
  · exact fun p hp => ⟨(hm p hp).1,(hm p hp).2.1,(hm p hp).2.2.1⟩
  intro p hp
  obtain ⟨h₁,h₂,_,hc⟩ := hm p hp
  exact splits hψ h₁ h₂ hd hc hr ht hh h hf hf₀

end DswBreach.Flags
end
end

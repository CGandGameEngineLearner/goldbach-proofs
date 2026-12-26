import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Matching

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

variable {D : Type*} [CommRing D]

def liftRat (σ : ℤ[X] →+* D) [Algebra ℚ D] : ℚ[X] →+* D :=
  (aeval (σ X) : ℚ[X] →ₐ[ℚ] D).toRingHom

lemma liftZ [Algebra ℚ D] (σ : ℤ[X] →+* D) (p : ℤ[X]) : liftRat σ (toQ p) = σ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [toQ_add,map_add,hp,hq,map_add]
  | monomial n a =>
    have he : σ (C a) = a := by simp
    rw [← C_mul_X_pow_eq_monomial,toQ_mul,toQ_pow,toQ_C,map_mul,map_pow,liftRat]
    simp [toQ]

lemma lift_C [Algebra ℚ D] (σ : ℤ[X] →+* D) (a : ℚ) :
    liftRat σ (C a) = algebraMap ℚ D a := aeval_C _ _

lemma cancelPlace [IsDomain D] [Algebra ℚ D] (σ : ℤ[X] →+* D)
    (hn : σ S.G.F ≠ 0) (i : Fin S.G.n) (j k : ℕ) (x : D) :
    σ (S.G.fZ i)^(j+k) ∣ σ S.G.F ^ j * x ↔ σ (S.G.fZ i)^k ∣ x := by
  have h := congrArg (liftRat σ) (toQF_eq S.ok i)
  have hcop := (cop_rest S.ok i).map (liftRat σ)
  rw [liftZ,map_mul,show liftRat σ (S.G.fQ i) = _ from liftZ σ _] at h
  rw [show liftRat σ (S.G.fQ i) = _ from liftZ σ _] at hcop
  have hf := left_ne_zero_of_mul (h ▸ hn)
  rw [h,mul_pow,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hf)]
  exact ⟨fun ha => hcop.pow.dvd_of_dvd_mul_left ha,fun ha => dvd_mul_of_dvd_right ha _⟩

def cfs (i : Fin S.G.n) : Fin 5 → ℚ[X] :=
  ![C ((P.E:ℚ)*S.fac i)*S.loc i 0, C ((P.E:ℚ)*S.fac i)*S.loc i 1,
    C ((P.E:ℚ)*S.fac i)*S.loc i 2, C ((P.E:ℚ)*S.fac i)*S.loc i 3,
    if (S.τ i).sq then C (P.E:ℚ) * (1 + toQ S.L ^ 2) else 0]
def checkAt (a : Fin 5 → D) (e x y : D) := a 3*y+(a 0 + a 1*e + a 2*x + a 4*x^2)
def check [Algebra ℚ D] (σ : ℤ[X] →+* D) (i : Fin S.G.n) (e x y : D) :=
  checkAt (fun j => liftRat σ (S.cfs P i j)) e x y

lemma probe_dvd [Algebra ℚ D] (σ : ℤ[X] →+* D) (i : Fin S.G.n) (e x y : D) :
    σ (S.G.fZ i)^(S.flag i + 1) ∣ S.probe P σ e x y -
       σ S.G.F ^ S.flag i * S.check P σ i e x y := by
  let f := σ (S.G.fZ i)
  have ha (j : Fin 4) : f^2 ∣ σ (P.A j) - σ S.G.F ^ S.flag i *
      (liftRat σ (C ((P.E:ℚ)*S.fac i)) * liftRat σ (S.loc i j)) := by
    have h := map_dvd (liftRat σ) (P.atLoc i j)
    rw [map_pow,show liftRat σ (S.G.fQ i) = _ from liftZ σ _,map_sub,liftZ,map_mul,map_pow,liftZ,
      map_mul] at h
    exact h
  have hh := dvd_add (dvd_add (dvd_add (ha 0) (dvd_mul_of_dvd_left (ha 1) e))
    (dvd_mul_of_dvd_left (ha 2) x)) (dvd_mul_of_dvd_left (ha 3) y)
  have hf : f ∣ σ S.G.F := map_dvd σ (by rw [S.ok.F_eq];exact Finset.dvd_prod_of_mem _ (mem_univ i))
  have hg := dvd_trans hf (map_dvd σ S.ok.Fγ)
  have hc : liftRat σ (C (P.E:ℚ)) = (P.E:D) := by rw [lift_C,map_natCast]
  have hs : f^2 ∣ σ S.G.F * P.E *
       (x^2+(σ S.L*x+σ S.G.F*y)^2-σ S.G.γ*x*(σ S.L*x+σ S.G.F*y)) -
       σ S.G.F * (P.E*(1+σ S.L^2)*x^2) := by
    have h := dvd_sub (dvd_mul_of_dvd_left hf ((P.E:D)*(2*σ S.L*x*y + σ S.G.F*y^2)))
      (dvd_mul_of_dvd_left hg ((P.E:D)*x*(σ S.L*x+σ S.G.F*y)))
    rw [pow_two];convert mul_dvd_mul hf h using 1;ring
  cases ht : (S.τ i).sq
  · have h1 := dvd_mul_of_dvd_left hf ((P.E:D)*(x^2+(σ S.L*x+σ S.G.F*y)^2 -
        σ S.G.γ*x*(σ S.L*x+σ S.G.F*y)))
    simp only [probe,sumRow,check,checkAt,flag,cfs,ht,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,
      Matrix.tail_cons,Bool.false_eq_true,ite_false,pow_zero,zero_add,pow_one,map_mul,map_zero] at hh ⊢
    convert dvd_add ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hh) h1 using 1;ring
  · simp only [probe,sumRow,check,checkAt,flag,cfs,ht,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,
      ite_true,pow_one,map_mul,map_add,map_one,map_pow,liftZ,hc] at hh ⊢
    convert dvd_add hh hs using 1;ring

lemma div_eq {a b c : D} (h : a ∣ b-c) : a ∣ b ↔ a ∣ c :=
  ⟨fun hb => (dvd_sub_right hb).mp h,fun hc => (dvd_sub_left hc).mp h⟩

theorem places [Algebra ℚ D] [IsDomain D] (σ : ℤ[X] →+* D) (hn : σ S.G.F ≠ 0) (e x y : D) :
    σ S.G.H ∣ S.remQ P σ e x y ↔ ∀ i, σ (S.G.fZ i) ∣ S.check P σ i e x y := by
  have hi (i : Fin S.G.n) : σ (S.G.fZ i)^S.G.bx i ∣ S.remQ P σ e x y ↔
      σ (S.G.fZ i) ∣ S.check P σ i e x y := by
    rw [S.bx_eq,remQ,S.cancelPlace σ hn,div_eq (S.probe_dvd P σ i e x y),
      S.cancelPlace σ hn,pow_one]
  rw [fwd_H_eq_prod S.ok,map_prod]
  simp only [map_pow]
  refine ⟨fun h i => (hi i).mp ((Finset.dvd_prod_of_mem
    (fun j => σ (S.G.fZ j)^S.G.bx j) (mem_univ i)).trans h),fun h => ?_⟩
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) (fun i _ => (hi i).mpr (h i))
  have hc := (S.ok.cop i j hij).map (liftRat σ)
  unfold fQ at hc
  rw [liftZ,liftZ] at hc
  exact hc.pow

end Chart

end
end SFP

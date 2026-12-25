import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ParameterEstimates

-- TableSetup

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

structure Setup (s d q : ℕ) (V B δ T : ℝ) (a : ℕ) (x : ℝ)
    (p r : ℕ) (τ ρ : ℝ) (k A H D C S X Y : ℕ) : Prop extends Data s d q V B δ T a x where
  one : 1 ≤ τ
  two : τ ≤ 2
  exactR : ρ*τ = x
  floorR : 1.5 ≤ ρ
  gain : ρ ≤ reserve r a * log q
  power : (↑(p^r:ℕ):ℝ) * τ^2 ≤ 4*d
  kmin : ratio s d q * V < k
  kmax : (k:ℝ) ≤ ratio s d q * V + 1
  amin : 339*d*T ≤ (A:ℝ)*ρ
  amax : (A:ℝ)*ρ ≤ 340*d*T
  hmin : T/300 ≤ H
  hmax : (H:ℝ) ≤ T/300+1
  dmin : k*T ≤ (D+1:ℝ)*denom s d x
  dmax : (D:ℝ)*denom s d x ≤ k*T
  cmin : exp (k*T) ≤ C
  cmax : (C:ℝ) ≤ exp (k*T)+1
  smax : (S:ℝ)*log (radix p) ≤ levels s d q x
  xmax : s*X < A*radix p^S
  xmin : targetWidth s d q x * T < X
  ymin : k/(50*(s:ℝ)) < (Y:ℝ)+1
  ymax : (Y:ℝ) ≤ k/(50*(s:ℝ))

lemma Data.setup (h : Data s d q V B δ T a x) (hp : p^r ≤ 4*d) :
    ∃ τ ρ k A H D C S X Y, Setup s d q V B δ T a x p r τ ρ k A H D C S X Y := by
  have hs := h.size
  have hd := h.degree
  have ht := h.tp
  have hx : 0 < x := by linarith [h.dx]
  obtain ⟨τ,ρ,h1,h2,he,h3,hg,hp'⟩ : ∃ τ ρ : ℝ, 1 ≤ τ ∧ τ ≤ 2 ∧ ρ*τ = x ∧
      1.5 ≤ ρ ∧ ρ ≤ reserve r a * log q ∧ (↑(p^r:ℕ):ℝ) * τ^2 ≤ 4*d := by
    by_cases hr : r = 0
    · refine ⟨2,x/2,by norm_num,le_rfl,by ring,by linarith [h.dx],?_,?_⟩
      · rw [reserve,ite_eq_left hr]; linarith [h.precision.value,h.qx]
      rw [hr,pow_zero,Nat.cast_one]; linarith [h.dd]
    refine ⟨1,x,le_rfl,by norm_num,mul_one _,by linarith [h.dx],?_,?_⟩
    · rw [reserve,ite_eq_right hr,h.precision.value]
    simpa using (Nat.cast_le (α := ℝ) |>.mpr hp)
  have hr : 0 < ρ := by linarith
  have hrx : ρ ≤ x := he ▸ le_mul_of_one_le_right hr.le h1
  let k := ⌊ratio s d q*V⌋₊+1
  let A := ⌈339*d*T/ρ⌉₊
  let H := ⌈T/300⌉₊
  let D := ⌊k*T/denom s d x⌋₊
  let C := ⌈exp (k*T)⌉₊
  let X := ⌊targetWidth s d q x*T⌋₊+1
  let Y := ⌊k/(50*(s:ℝ))⌋₊
  have hw := h.target_ge
  have hw' := zero_lt_one.trans_le hw
  have hW := one_le_mul_of_one_le_of_one_le hw (by linarith [h.tmin] : 1 ≤ T)
  have ha : 339*d*T ≤ (A:ℝ)*ρ := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hb : T ≤ (A:ℝ)*x := by
    have h4 := mul_le_mul_of_nonneg_left hrx (Nat.cast_nonneg A (α := ℝ))
    linarith [le_mul_of_one_le_left ht.le h.dd]
  obtain ⟨S,hS,hS'⟩ := logarithmic_steps (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [h.ds] : 1 ≤ 2*(s:ℝ)) hw)
    (by linarith [h.dx] : 1 ≤ x)) (prime p)
  have hP := h.rpos
  have hu := zero_lt_one.trans_le h.rate
  have hv := h.vol
  refine ⟨τ,ρ,k,A,H,D,C,S,X,Y,h,h1,h2,he,h3,hg,hp',?_,?_,ha,?_,Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by positivity)).le,?_,?_,Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by positivity)).le,hS'.trans h.level_log,?_,?_,Nat.lt_floor_add_one _,
    Nat.floor_le (by positivity)⟩
  · rw [show k = _+1 from rfl,Nat.cast_succ]; exact Nat.lt_floor_add_one _
  · unfold k; rw [Nat.cast_succ]; exact add_le_add_left (Nat.floor_le (by positivity)) _
  · have h4 := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 339*d*T/ρ)).le hr.le
    rw [add_mul,div_mul_cancel₀ _ hr.ne'] at h4
    unfold A
    linarith [h.xT,le_mul_of_one_le_left ht.le h.dd]
  · exact (div_le_iff₀ hP).mp (Nat.lt_floor_add_one _).le
  · exact (le_div_iff₀ hP).mp (Nat.floor_le (by positivity))
  · have h4 : (X:ℝ) ≤ 2*(targetWidth s d q x*T) := by
      unfold X
      rw [Nat.cast_succ]; linarith [Nat.floor_le (show 0 ≤ targetWidth s d q x*T by positivity)]
    have ha' : 0 < (A:ℝ) := pos_of_mul_pos_left (ht.trans_le hb) hx.le
    have h5 := mul_lt_mul_of_pos_left hS ha'
    have h6 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*s*targetWidth s d q x by positivity)
    exact_mod_cast (show (s:ℝ)*X < A*(radix p:ℝ)^S by
      linarith only [h5,h6,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg s (α := ℝ))])
  · unfold X; rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableRounding

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma rp : 0 < ρ := by linarith [h.floorR]
lemma rx : ρ ≤ x := (le_mul_of_one_le_right h.rp.le h.one).trans_eq h.exactR
lemma big : 1000*s*denom s d x < k := h.growth.trans_lt h.kmin
lemma huge : 20000*(s:ℝ)^2 ≤ ratio s d q * V := by
  refine le_trans ?_ h.growth
  linarith only [mul_le_mul_of_nonneg_left h.dR (Nat.cast_nonneg s (α := ℝ)),
    sq_nonneg (s:ℝ),mul_nonneg (Nat.cast_nonneg s (α := ℝ)) (show 0 ≤ x by linarith [h.dx])]
lemma ks : 20000*(s:ℝ) ≤ k := by
  exact (show 20000*(s:ℝ) ≤ 20000*(s:ℝ)^2 by nlinarith [h.ds]).trans
    (h.huge.trans h.kmin.le)
lemma km : 20*(s:ℝ)^2 ≤ k :=
  (by linarith [sq_nonneg (s:ℝ)] : 20*(s:ℝ)^2 ≤ 20000*(s:ℝ)^2).trans (h.huge.trans h.kmin.le)
lemma kp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by linarith [h.ks,h.ds])
lemma ap : 0 < A := by
  have hd := h.degree
  have ht := h.tp
  exact Nat.cast_pos (α := ℝ) |>.mp (pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) h.amin) h.rp.le)
lemma hp : 0 < H := Nat.cast_pos (α := ℝ) |>.mp (by linarith [h.hmin,h.tp])
lemma cp : 0 < C := Nat.cast_pos (α := ℝ) |>.mp ((exp_pos _).trans_le h.cmin)
lemma limit_k : (k:ℝ) ≤ 2*ratio s d q * V := by
  linarith only [h.kmax,h.huge,show 1 ≤ 20000*(s:ℝ)^2 by nlinarith [h.ds]]
lemma sR : (S:ℝ) ≤ 2*denom s d x := by
  have h1 := log_le_log (by norm_num : (0:ℝ) < 2) (Path.two p)
  linarith only [h.smax,h.room,h.dx,log_natCast_nonneg d,Nat.cast_nonneg s (α := ℝ),
    mul_le_mul_of_nonneg_left (half_log_two.trans h1) (Nat.cast_nonneg S (α := ℝ))]
lemma steps : (S:ℝ)+1 ≤ 0.0006*k := by
  linarith only [h.sR,h.big,mul_le_mul_of_nonneg_right h.ds h.rpos.le,h.ks,h.ds]
lemma yl : (k:ℝ) ≤ 60*s*Y := by
  have hs := h.size
  have ht := (div_lt_iff₀ (by positivity : 0 < 50*(s:ℝ))).mp h.ymin
  linarith only [ht,h.ks,Nat.cast_nonneg s (α := ℝ)]
lemma yp : 0 < Y := by
  have hk := h.kp
  exact Nat.cast_pos (α := ℝ) |>.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) h.yl) (by positivity))
lemma mult :
    10*(0.026*k) + 15*s*(k/(21*(s:ℝ))) + ↑(s*S+1:ℕ) + ↑(s*Y+1:ℕ) ≤ (k:ℝ)+1 := by
  have hs := h.size
  have hh : 15*s*(k/(21*(s:ℝ))) = 15*k/21 := by field_simp
  rw [hh]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h.sR (Nat.cast_nonneg s (α := ℝ)),h.big,
    (le_div_iff₀ (by positivity : 0 < 50*(s:ℝ))).mp h.ymax,h.ks,h.ds]

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma wp : 0 < width s d k x τ := by
  have hs := h.size
  have hd := h.degree
  have hk := h.kp
  have ht := zero_lt_one.trans_le h.one
  have hx : 0 < x := by linarith [h.dx]
  have hm : 0 < s-1 := by omega
  unfold width
  positivity

omit h in
lemma volume_box {w : ℝ} (hu : ∀ i, 0 < logHeight₁ (u i)) (hw : 0 < w)
    (hq : 1 < q) (hs : 4 ≤ s) (a : ℕ) :
    ∃ (L : Fin (s-1) → ℕ) (J : ℕ), 0 < J ∧
      (J-1)*q^a < ∏ i, (L i+1) ∧ w^(s-1) ≤ J*(q:ℝ)^a * vol s u ∧
      ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ w := by
  let L i := ⌊w / logHeight₁ (u i)⌋₊
  have hv : 0 < vol s u := prod_pos fun i _ ↦ hu i
  let z := w^(s-1)/((q:ℝ)^a * vol s u)
  have hz : 0 < z := by unfold z; positivity
  have hj : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz
  refine ⟨L,⌈z⌉₊,hj,?_,?_,fun i ↦ ?_⟩
  · have he : (↑(⌈z⌉₊-1:ℕ):ℝ) < z := by
      rw [Nat.cast_sub hj,Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hz.le]
    have hh := (lt_div_iff₀ (show 0 < (q:ℝ)^a * vol s u by positivity)).mp he
    have hh' : w^(s-1) ≤ (↑(∏ i, (L i + 1)):ℝ) * vol s u := by
      rw [Nat.cast_prod,vol,← prod_mul_distrib]
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (s := univ) (f := fun _ : Fin (s-1) ↦ w)
          (g := fun i ↦ (↑(L i+1:ℕ):ℝ) * logHeight₁ (u i)) (fun _ _ ↦ hw.le)
          (fun i _ ↦ (div_le_iff₀ (hu i)).mp (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))
    rw [← mul_assoc] at hh
    exact_mod_cast lt_of_mul_lt_mul_right (hh.trans_le hh') hv.le
  · rw [mul_assoc]; exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  · rw [mul_comm]; exact (le_div_iff₀ (hu i)).mp (Nat.floor_le (div_nonneg hw.le (hu i).le))

lemma side_le : 36*d * width s d k x τ ≤ sideFactor s x * Y := by
  have hd := h.degree
  have hs := h.size
  have hm : 0 < s-1 := by omega
  have hx : 0 < x := by linarith [h.dx]
  rw [width,sideFactor]
  field_simp
  have hh := mul_le_mul h.yl h.two (zero_le_one.trans h.one) (by positivity)
  linarith only [hh,mul_nonneg (Nat.cast_nonneg s (α := ℝ)) (Nat.cast_nonneg Y (α := ℝ))]

lemma side_abs : 36*d * width s d k x τ ≤ 2*k*q := by
  have hd := h.degree
  have hs := h.size
  have hm : 0 < s-1 := by omega
  have hq := h.residue
  have hx : 0 < x := by linarith [h.dx]
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hh : x ≤ 2*↑(s-1:ℕ)*(q:ℝ) := by
    linarith only [h.precision.high,log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ)),
      mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (s-1) (α := ℝ)),
      mul_le_mul_of_nonneg_right h.dm (Nat.cast_nonneg q (α := ℝ)),Nat.cast_nonneg q (α := ℝ)]
  have ht := mul_le_mul hh h.two (zero_le_one.trans h.one) (by positivity)
  have hk := h.kp
  unfold width
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_right h.ds
    (show 0 ≤ (↑(s-1:ℕ):ℝ)*q by positivity),
    mul_nonneg (Nat.cast_nonneg (s-1) (α := ℝ)) (Nat.cast_nonneg q (α := ℝ))]

lemma weighted {u : Fin (s-1) → K} (hl : ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ width s d k x τ) :
    (↑(p^r:ℕ):ℝ)*boxCost u L 0 ≤ k/(21*(s:ℝ))*ρ := by
  have hs := h.size
  have hd := h.degree
  have hm : 0 < s-1 := by omega
  have ht := zero_lt_one.trans_le h.one
  have hh : boxCost u L 0 ≤ ↑(s-1:ℕ)*width s d k x τ := by
    unfold boxCost
    simpa [mul_comm] using sum_le_card_nsmul _ _ _ (fun i (_ : i ∈ (univ : Finset (Fin (s-1)))) ↦ hl i)
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  rw [width,← h.exactR]
  have hr := h.rp
  have hk := h.kp
  field_simp
  linarith only [h.power]

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableWide

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma small_sides (hd : d = Module.finrank ℚ K) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hl : ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ width s d k x τ) (i) :
    (L i:ℝ) ≤ 36*d*width s d k x τ := by
  have hd' := h.degree
  have hh := height_floor _ (hu i) (hi.not_root _)
  rw [← hd] at hh
  have h1 := (div_le_iff₀ (by positivity : 0 < 36*(d:ℝ))).mp hh
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (L i) (α := ℝ)),
    mul_le_mul_of_nonneg_left (hl i) (show (0:ℝ) ≤ 36*d by positivity)]

lemma wide (hd : d = Module.finrank ℚ K) (hV : V = vol s u)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hl : ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ width s d k x τ) :
    Width s u L D X Y (sideFactor s x) T (2*ratio s d q) := by
  have hs := h.size
  have hr := h.rate
  have hg := h.side
  have hp := h.tp
  have hh := h.degree
  have hv := h.vol
  refine ⟨hs,by linarith,by linarith [h.tmin],by linarith,by rwa [← hV],h.yp,
    fun i ↦ (h.small_sides hd hu hi hl i).trans h.side_le,fun i ↦ (hl i).trans
      ((le_mul_of_one_le_left h.wp.le (by linarith [h.dd] : 1 ≤ 36*(d:ℝ))).trans h.side_le),?_,?_,?_⟩
  · have hr' : (s:ℝ) ≤ denom s d x := by linarith [h.dR,h.dx,h.ds]
    have h1 := mul_le_mul_of_nonneg_left h.yl hp.le
    have h2 := mul_le_mul_of_nonneg_right hg (show 0 ≤ (s:ℝ)*Y*T by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ) by positivity)
    linarith only [h.dmax,h1,h2,mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg D (α := ℝ)),
      show 0 ≤ (s:ℝ)*Y*T by positivity]
  · rw [← hV]
    exact (h.ymax.trans (div_le_self (Nat.cast_nonneg _)
      (show (1:ℝ) ≤ 50*s by linarith [h.ds]))).trans h.limit_k
  · rw [← hd,mul_right_comm]
    exact h.xmin

lemma logJ (hJ : 0 < J) (hc : (J-1)*q^a < ∏ i, (L i + 1))
    (hl : ∀ i, (L i:ℝ) ≤ 2*k*q) : log J ≤ s*T := by
  have hs := h.size
  have hq := h.residue
  have hk := h.kp
  have he : J ≤ ∏ i, (L i+1) := by
    have hh := Nat.le_mul_of_pos_right (J-1) (show 0 < q^a by positivity)
    omega
  have h1 := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hJ) (Nat.cast_le.mpr he)
  rw [Nat.cast_prod,log_prod (fun i _ ↦ by positivity)] at h1
  have h2 (i) : log (↑(L i+1:ℕ)) ≤ T := by
    have h0 : (1:ℝ) ≤ k*(q:ℝ) := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr hk) (Nat.one_le_cast.mpr hq.le)
    have ht := log_le_log (show 0 < (↑(L i+1:ℕ):ℝ) by positivity)
      (show (↑(L i+1:ℕ):ℝ) ≤ 4*k*q by rw [Nat.cast_succ]; linarith [hl i])
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at ht
    linarith [h.log_k hk h.limit_k,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  refine h1.trans ((sum_le_sum (fun i _ ↦ h2 i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) h.tp.le

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableGrid

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma grid_log (hn : N ≤ gridCap p s S A) :
    1 + log (1 + (N:ℝ)/H) + (1+x) ≤ denom s d x := by
  have hs := h.size
  have hd := h.degree
  have hp := h.hp
  have hq := (prime p).pos
  have hr : 1 ≤ (radix p:ℝ) := Nat.one_le_cast.mpr hq
  have hA : (A:ℝ)/H ≤ 102000*d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.amax,mul_le_mul_of_nonneg_left h.hmin (Nat.cast_nonneg d (α := ℝ)),
      mul_le_mul_of_nonneg_left h.floorR (Nat.cast_nonneg A (α := ℝ)),Nat.cast_nonneg A (α := ℝ)]
  have hh : 1 + (N:ℝ)/H ≤ 612000*d * (radix p:ℝ)^S * (radix p:ℝ)^(s-1) := by
    have h1 := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn)
      (Nat.cast_nonneg H (α := ℝ))
    rw [gridCap] at h1
    push_cast at h1
    have h2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h.dd (one_le_pow₀ (n := S) hr)) (one_le_pow₀ (n := s-1) hr)
    have h3 := mul_le_mul_of_nonneg_right hA
      (show 0 ≤ (radix p:ℝ)^S * (radix p:ℝ)^(s-1) by positivity)
    simp only [div_eq_mul_inv] at h1 h3 ⊢
    linarith only [h1,h2,h3]
  have hh' := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) (by positivity),Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hh'
  have hl := log_le_log (by norm_num : (0:ℝ) < 612000) (by norm_num : (612000:ℝ) ≤ 2^20)
  rw [log_pow] at hl
  push_cast at hl
  have h2 : log (radix p) ≤ 2 :=
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith [three p])
  linarith only [hh',hl,log_two_lt_d9,h.room,h.smax,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s:ℝ)-1 by linarith [h.ds])]

lemma dlog : log (D+1:ℝ) ≤ 2*T := by
  have hk := h.kp
  have ht := h.tp
  have h1 : (D:ℝ) ≤ k*T := (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ denom s d x by linarith [h.dR,h.dx,h.ds])).trans h.dmax
  have h2 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hk : (1:ℝ) ≤ k)
    (by linarith [h.tmin] : 1 ≤ T)
  have hh := log_le_log (by positivity) (show D+1 ≤ 2*k*T by linarith)
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at hh
  linarith [h.log_k hk h.limit_k,h.dq,h.logT,h.tmin,log_two_lt_d9]

lemma clog : log C ≤ k*T+1 := by
  have ht := h.tp
  have h1 := log_le_log (Nat.cast_pos.mpr h.cp) h.cmax
  have he := log_le_log (by positivity) (show exp (k*T)+1 ≤ exp (k*T+1) by
    rw [exp_add]; nlinarith [exp_ge_two,one_le_exp_iff.mpr (show 0 ≤ k*T by positivity)])
  rw [log_exp] at he
  exact h1.trans he

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableRow

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma row (hJ : 0 < J) (hj : log J ≤ s*T) (hn : N ≤ gridCap p s S A) :
    rowCost B (2*k*q) J H D C N k + D*(1+x) ≤ 4.3*k*T := by
  have hc := h.cp
  have ht := h.tp
  have hl := limit_pos H D N k
  have h1 := h.grid_log hn
  have h2 := limit_log H D N k
  rw [Feldman.fee,Feldman.arch] at h2
  rw [rowCost,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left (h.coeff_log h.kp h.limit_k) (Nat.cast_nonneg k (α := ℝ))
  have h4 := mul_le_mul_of_nonneg_left (log_lcm H) (Nat.cast_nonneg k (α := ℝ))
  have h5 := mul_le_mul_of_nonneg_left h.hmax (Nat.cast_nonneg k (α := ℝ))
  have h6 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D (α := ℝ))
  have h7 := mul_le_mul_of_nonneg_right h.ks ht.le
  have h8 := mul_le_mul_of_nonneg_left h.tmin (Nat.cast_nonneg k (α := ℝ))
  linarith only [hj,h.dlog,h.clog,h2,h3,h4,h5,h6,h.dmax,h7,h8,h.hmax,h.tmin,
    mul_le_mul_of_nonneg_right h.ds ht.le]

lemma local_row {v : FinitePlace K} (hl : loss v p ≤ d) (hJ : 0 < J) (hj : log J ≤ s*T) :
    degBase p * (d * rowCost B (2*k*q) J H D C (gridCap p s S A) k) +
      D * (loss v p + ρ) ≤ A * (0.026*k) * ρ := by
  have hd := h.degree
  have ht := h.tp
  have hh : loss v p + ρ ≤ d * (1+x) := by
    linarith only [hl,h.rx,le_mul_of_one_le_left (show 0 ≤ x by linarith [h.dx]) h.dd]
  have hb : 1 ≤ degBase p := by rw [b_eq]; linarith [Path.two p]
  have hb' : degBase p ≤ 2 := by rw [b_eq]; linarith [three p]
  have h1 := mul_le_mul_of_nonneg_left (h.row hJ hj (le_refl (gridCap p s S A)))
    (show 0 ≤ degBase p * d by have := bpos p; positivity)
  have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ d * D * (1+x) by
    have : 0 < x := (by linarith [h.dx]); positivity)
  have h3 := mul_le_mul_of_nonneg_right hb' (show 0 ≤ d * k * T by positivity)
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D (α := ℝ)),
    mul_le_mul_of_nonneg_right h.amin (Nat.cast_nonneg k (α := ℝ)),show 0 ≤ d * k * T by positivity]

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableStart

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma start_money (hd : d = Module.finrank ℚ K)
    (hl : ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ width s d k x τ)
    (hJ : 0 < J) (hj : log J ≤ s*T) :
    let E := costAt (p^r) u L 0 (J*(D+1)) (C*((radix p^S)^k * limit H D (radix p^S*A) k):ℕ)
      B (2*k*q) k A
    2 * (log 5 + 2*E) ≤ 45*d*k*T := by
  have hs := h.size
  have hc := h.cp
  have ha := h.ap
  have ht := h.tp
  have hq := (prime p).pos
  have hm := limit_pos H D (radix p^S*A) k
  have hh : radix p^S*A ≤ gridCap p s S A := by
    unfold gridCap
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (pow_pos hq _)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have h1 := h.row hJ hj hh
  have h2 := h.weighted hl
  have h3 : A * (k/(21*(s:ℝ))*ρ) ≤ 340*d*T*k/84 := by
    have he : A * (k/(21*(s:ℝ))*ρ) = A*ρ*k/(21*s) := by ring
    rw [he]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h.amax (Nat.cast_nonneg _))
      (by norm_num) (by linarith [h.ds])
  have h4 : 125 ≤ d*k*T := le_trans h.tmin
    (le_mul_of_one_le_left ht.le (one_le_mul_of_one_le_of_one_le h.dd (Nat.one_le_cast.mpr h.kp)))
  have h5 := mul_le_mul_of_nonneg_left (h.smax.trans h.initial)
    (show 0 ≤ (d:ℝ)*k by positivity)
  dsimp only [costAt,weightCost]
  rw [← hd,Nat.cast_mul C,log_mul (by positivity) (by positivity),Nat.cast_mul ((radix p^S)^k),
    log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,Nat.cast_pow,log_pow,
    Nat.cast_mul (p^r)]
  rw [rowCost,Nat.cast_mul C,log_mul (by positivity) (by positivity)] at h1
  have hx : 0 ≤ 1+x := by linarith [h.dx]
  linarith only [h3,h4,h5,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d (α := ℝ)),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg A (α := ℝ)),
    mul_nonneg (show 0 ≤ (d:ℝ)*D by positivity) hx,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

lemma start (hd : d = Module.finrank ℚ K)
    (hl : ∀ i, logHeight₁ (u i) * (L i:ℝ) ≤ width s d k x τ)
    (hJ : 0 < J) (hj : log J ≤ s*T)
    (hv : width s d k x τ ^ (s-1) ≤ J * (q:ℝ)^a * V) :
    startCount s u L B (2*k*q) p r J H D C A k S := by
  have ht := h.tp
  have hk := h.kp
  have hc := h.cp
  have ha : A*x ≤ 340*d*T*τ := by
    rw [← h.exactR,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.amax (zero_le_one.trans h.one)
  have h1 := count_finish h.size h.degree h.residue h.one h.precision h.km h.vol ht h.rpos h.kmin
    ha h.dmin hv hJ
  have h2 := log_le_log (exp_pos _) h.cmin
  rw [log_exp] at h2
  have h3 := h2.trans (log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one))
  unfold startCount
  dsimp only
  refine (mul_le_mul_of_nonneg_right (h.start_money hd hl hJ hj) (Nat.cast_nonneg _)).trans_lt ?_
  linarith only [mul_lt_mul_of_pos_left h1 (show 0 < k*T by positivity),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (J*(D+1)) (α := ℝ))]

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TablePeak

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

omit h in
lemma local_loss (hp : p.Prime) :
    loss v p ≤ 0.7*Module.finrank ℚ K := by
  have hm := Nat.sub_pos_of_lt hp.one_lt
  have hp' := hp.pos
  have h1 : (p:ℝ) ≤ 2^(p-1) := by
    exact_mod_cast (show p ≤ 2^(p-1) by have := Nat.lt_pow_self (by decide : 1 < 2) (n := p-1); omega)
  have h2 := log_le_log (by positivity) h1
  rw [log_pow] at h2
  have h3 : log p ≤ ↑(p-1:ℕ)*(0.7:ℝ) := h2.trans
    (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))
  rw [loss,div_le_iff₀ (by positivity)]
  exact (nat_local v hp.ne_zero).trans ((mul_le_mul_of_nonneg_left h3
    (Nat.cast_nonneg _)).trans_eq (by ring))

lemma multiplier : 0.026*k + 6*(k/(21*(s:ℝ))) + ((S:ℝ)+1) ≤ 0.0982*k := by
  have h1 : k/(21*(s:ℝ)) ≤ k/(84:ℝ) := div_le_div_of_nonneg_left
    (by positivity) (by norm_num) (by linarith [h.ds])
  linarith only [h1,h.steps,Nat.cast_nonneg k (α := ℝ)]

lemma bounded_log : log B ≤ 2*T := by
  have hs := h.size
  have h1 := h.logB h.tp
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at h1
  linarith only [h1,h.logT,h.basic,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg s (α := ℝ)),log_two_gt_d9,
    sq_nonneg (s:ℝ),Nat.cast_nonneg s (α := ℝ),
    mul_nonneg (by positivity : (0:ℝ) ≤ s+2) (log_nonneg h.dd),
    mul_nonneg (by positivity : (0:ℝ) ≤ s+1) (log_natCast_nonneg q)]

lemma peak_limit (e : ℝ) (he : 0 ≤ e) (hd : e ≤ 0.7*d) :
    peak p s S A (0.026*k) (k/(21*s)) * (ρ+2*e) + e + d*log B ≤
      66*3^(s-1)*d^2*ratio s d q*V*T := by
  have ht := h.tp
  have hr := h.rp
  have hs := h.size
  have hk := h.kp
  have hd' := h.degree
  have h1 : ρ+2*e ≤ 1.94*d*ρ := by
    linarith only [hd,le_mul_of_one_le_left hr.le h.dd,
      mul_le_mul_of_nonneg_left h.floorR (Nat.cast_nonneg d (α := ℝ)),
      Nat.cast_nonneg d (α := ℝ)]
  have h2 : peak p s S A (0.026*k) (k/(21*s)) * (ρ+2*e) ≤
      64.8*3^(s-1)*d^2*k*T := by
    unfold peak
    have hq := (prime p).pos
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (three p) (s-1)) (Nat.cast_nonneg _))
        h.multiplier (by positivity) (by positivity)) h1 (by positivity) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h.amax
        (show 0 ≤ (3:ℝ)^(s-1)*k*d by positivity),
      show 0 ≤ (3:ℝ)^(s-1)*d^2*k*T by positivity]
  have h3 : 15*d*T ≤ 3^(s-1)*d^2*k*T := by
    have hk' : (15:ℝ) ≤ k := by linarith [h.ks,h.ds]
    have he' : 1 ≤ (3:ℝ)^(s-1)*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h.dd
    have h3 := mul_le_mul he' hk' (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ d*T by positivity)]
  have h4 : e+d*log B ≤ 3*d*T := by
    linarith only [hd,mul_le_mul_of_nonneg_left h.bounded_log (Nat.cast_nonneg d (α := ℝ)),
      mul_le_mul_of_nonneg_left h.tmin (Nat.cast_nonneg d (α := ℝ)),Nat.cast_nonneg d (α := ℝ)]
  have h5 : 65*(k:ℝ) ≤ 66*ratio s d q*V := by linarith only [h.kmax,h.ks,h.ds]
  linarith only [h2,h3,h4,mul_le_mul_of_nonneg_right h5 (show 0 ≤ (3:ℝ)^(s-1)*d^2*T by positivity)]

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Setup
variable (h : Setup s d q V B δ T a x p r τ ρ k A H D C S X Y)
include h

lemma constants :
    4752000 * ((252 * exp 1 ^ 2) * d^2)^(s-1) * d^4 ≤
      (16 * exp 1 * d) ^ (2 * (s+1)) * sqrt s * log (2*(d:ℝ)) * d := by
  have hs := h.size
  have hd := h.degree
  have hl : 0.69 ≤ log (2*(d:ℝ)) := by linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*d by linarith [h.dd])]
  have ht : 2 ≤ sqrt s := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [h.ds])
  have hc : (4752000:ℝ) ≤ (16*exp 1)^4 * sqrt s * log (2*(d:ℝ)) * d := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul (mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left exp_one_gt_d9.le
        (by norm_num : (0:ℝ) ≤ 16)) 4) ht (by norm_num) (by positivity))
        hl (by norm_num) (by positivity)) h.dd (by norm_num)
        (by have : 0 < log (2*(d:ℝ)) := by linarith
            positivity))
    norm_num
  have h1 : 252 * exp 1 ^ 2 * d^2 ≤ (16*exp 1*d)^2 := by
    linarith only [show 0 ≤ exp 1^2*(d:ℝ)^2 by positivity]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hc (pow_le_pow_left₀ (by positivity) h1 _)
    (by positivity) ((by norm_num : (0:ℝ) ≤ 4752000).trans hc)) (by positivity)).trans_eq ?_
  rw [show 2*(s+1) = 2*(s-1)+4 by omega,pow_add,pow_mul,mul_pow (16*exp 1) (d:ℝ) 4]
  ring

lemma cash :
    66*3^(s-1)*d^2*ratio s d q*V*T ≤ U s d q V B δ / unitFactor s d := by
  have hs := h.size
  have hd := h.degree
  have hq := h.residue
  have hv := h.vol
  have ht := h.tp
  have hL : 0 < log (2*(s:ℝ)*d) := by linarith [h.dL]
  have hl : 0 < log q := by linarith [h.dq]
  have hf := unitFactor_pos s hd
  have hc := C_pos (by omega : 2 ≤ s) hd hq
  rw [le_div_iff₀ hf,U]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le)
  rw [h.scale,UnitFiniteProductEstimate.C,UnitFiniteProductEstimate.A,unitFactor,P,ratio,
    show (d:ℝ)^s = (d:ℝ)^(s-1)*d by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  have hh := h.constants
  rw [show (252:ℝ) = 3*84 by norm_num] at hh
  simp only [mul_pow] at hh ⊢
  field_simp
  rw [← pow_mul (d:ℝ) 2,Nat.mul_comm 2 (s-1),pow_mul (d:ℝ) (s-1) 2,mul_comm 2 (d:ℝ)] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [show (2:ℝ)*s*d = d*s*2 by ring] at hL
  linarith only [mul_le_mul_of_nonneg_right hh hL.le]

end Setup
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableComplete

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

theorem complete (h : Core v s u t B δ p r)
    (hr : Raised s (Module.finrank ℚ K) (normQ v) (vol s u) B δ) : False := by
  obtain ⟨T,a,x,hd⟩ := data h hr
  obtain ⟨τ,ρ,k,A,H,D,C,S,X,Y,hp⟩ := hd.setup h.depth_le
  have hu (i) := ht_pos h.nonzero h.indep i
  obtain ⟨L,J,hJ,hvol,hcard,hL⟩ := Setup.volume_box hu hp.wp hd.residue hd.size a
  have hs := h.size
  have hk := hp.kp
  have hq := hd.residue
  have hl (i) := (hp.small_sides rfl h.nonzero h.indep hL i).trans hp.side_abs
  have hj := hp.logJ hJ hvol hl
  have he := Setup.local_loss (v := v) h.config.prime
  have he' : loss v p ≤ Module.finrank ℚ K := by
    linarith [Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ)]
  have hf : 1 ≤ 2*(k:ℝ)*normQ v :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (Nat.one_le_cast.mpr hk)) (Nat.one_le_cast.mpr hq.le)
  refine no_table h ⟨A,S,J,H,D,C,k,X,Y,L,2*k*normQ v,0.026*k,k/(21*s),sideFactor s x,T,
    2*ratio s (Module.finrank ℚ K) (normQ v),a,ρ,hp.precision.positive,hp.gain,hf,hl,hJ,hvol,
    hp.hp,hp.cp,hp.start rfl hL hJ hj hcard,?_,hp.mult,hp.xmax,
    hp.wide rfl rfl h.nonzero h.indep hL⟩
  refine ⟨by omega,hp.ap,hp.rp,by positivity,by positivity,hp.local_row he' hJ hj,hp.weighted hL,?_⟩
  rw [budget,unitMargin,le_sub_iff_add_le]
  exact (hp.peak_limit _ h.config.loss_pos.le he).trans hp.cash

theorem no_counter (h : Counter v s) : False := by
  obtain ⟨n,_,w,t,B,δ,p,r,hc,hr⟩ := h.raised_core
  exact complete hc hr

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

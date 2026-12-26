import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Launch

/-!
At layer n the points have at most 240ⁿ digits and there are more than 245ⁿ of them. The
exponential margin covers the interval between consecutive height cutoffs.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}
variable {W : ℕ → Prop} {S : Setup W} {e b : ℕ} {s t : ℤ} {p : Pt}

def xyz (x : QuadPt) : Pt := ![x 1,x 2,x 3]
lemma xyz_ext (t : ℤ) (p : Pt) : xyz (extend t p) = p := by funext i;fin_cases i <;> rfl
lemma ext_xyz (x : QuadPt) : extend (x 0) (xyz x) = x := by funext i;fin_cases i <;> rfl
def Good (S : Setup W) (b e : ℕ) (x : QuadPt) :=
  S.solves b e (x 0) (xyz x) ∧ x 0 = (dig b (x 3):ℤ)
def Class (S : Setup W) (b e M : ℕ) (x y : QuadPt) :=
  Good S b e y ∧ ∀ i, (M:ℤ) ∣ y i-x i

lemma good_word {x : QuadPt} (hb : 2 ≤ b) (hx : Good S b e x) :
    ∃ u, Reduced u ∧ S.D.Exact e u ∧ link S.X (S.T b e (x 0)) e u (xyz x) := by
  obtain ⟨h,h'⟩ := hx
  change x 0 = (dig b (xyz x 2):ℤ) at h'
  rw [h'] at h ⊢
  obtain ⟨u,hu,hl,he,_⟩ := S.digit_info (p:=xyz x) (e:=e) hb h
  exact ⟨u,hu,he,hl⟩

lemma in_class {x : QuadPt} {t : ℕ} (h : link S.X (S.T b e t) e w p)
    (hd : dig b (p 2) = t) (ht : (M:ℤ) ∣ (t:ℤ)-x 0) (hp : ∀ i, (M:ℤ) ∣ p i-xyz x i) :
    Class S b e M x (extend t p) := by
  refine ⟨⟨?_,congrArg (Nat.cast : ℕ → ℤ) hd.symm⟩,?_⟩
  · rw [xyz_ext];exact h.ev
  intro i;fin_cases i
  · exact ht
  · exact hp 0
  · exact hp 1
  · exact hp 2

lemma size_box {t H : ℕ} (hb : 2 ≤ b) (hr : Reduced w)
    (h : link S.X (S.T b e t) e w p) (hd : dig b (p 2) = t) (hh : b^t ≤ H) :
    ∀ i, (extend t p i).natAbs ≤ H := by
  obtain ⟨hx,hy,hz,hx',hy',_⟩ := core_at S.good S.X (S.size b e t) e _ hr _ _ _ h.1 h.2.1 h.2.2
  have h1 := lt_pow_dig hb hz
  rw [hd] at h1
  have h2 : (b:ℤ)^t ≤ (H:ℤ) := by exact_mod_cast hh
  have h3 := (Nat.lt_two_pow_self (n:=t)).le.trans ((Nat.pow_le_pow_left hb t).trans hh)
  intro i
  fin_cases i <;> simp [extend] <;> omega

abbrev Box (P : QuadPt → Prop) (H : ℕ) := {x : QuadPt // P x ∧ ∀ i, (x i).natAbs ≤ H}
lemma finite_box (P : QuadPt → Prop) (H : ℕ) : Finite (Box P H) := by
  have h : {x : QuadPt | P x ∧ ∀ i, (x i).natAbs ≤ H}.Finite := by
    apply (Set.finite_Icc (fun _ => -(H:ℤ)) (fun _ => (H:ℤ))).subset
    intro x hx
    exact ⟨fun i => by have := hx.2 i;dsimp;omega,fun i => by have := hx.2 i;dsimp;omega⟩
  exact h

lemma count_layer {x : QuadPt} {n H : ℕ} (hb : 2 ≤ b) (hh : b^(240^n) ≤ H)
    (hr : ∃ R : Finset Word, 245^n < R.card ∧ ∀ v ∈ R, hit S b e M (x 0) (xyz x) 0 0 0 n v) :
    245^n < Nat.card (Box (Class S b e M x) H) := by
  obtain ⟨R,hR,h⟩ := hr
  choose t p ht using fun w : ↥R => (h w w.2).2.2
  have hr' (w : ↥R) := (h w w.2).1
  have hl (w : ↥R) := (ht w).2.2.1
  let f (w : ↥R) : Box (Class S b e M x) H :=
    ⟨extend (t w) (p w), in_class (hl w) (ht w).2.2.2.1 (ht w).2.2.2.2.1 (ht w).2.2.2.2.2,
      size_box hb (hr' w) (hl w) (ht w).2.2.2.1
        ((Nat.pow_le_pow_right (by omega : 0 < b) (ht w).2.1).trans hh)⟩
  have hi : Function.Injective f := by
    intro u v he
    have he' : extend (t u) (p u) = extend (t v) (p v) := congrArg Subtype.val he
    have ht' : (t u:ℤ) = t v := congrFun he' 0
    have hp' : p u = p v := by simpa only [xyz_ext] using congrArg xyz he'
    have hu := hl u
    rw [ht',hp'] at hu
    exact Subtype.ext ((S.env_good b e (t v)).inj (hr' u) (hr' v) (hu.det (hl v)))
  let := finite_box (Class S b e M x) H
  have h1 := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h1
  exact hR.trans_le h1

open Real
lemma log_nat_top {b : ℕ} (hb : 1 < b) : Tendsto (Nat.log b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (b^n)] with H hH
  exact Nat.le_log_of_pow_le hb hH

lemma lower_count {x : QuadPt} (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) (hb : 2 ≤ b)
    (hm : 0 < M) (hx : Good S b e x) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N,
      c*Real.log H/Real.log (Real.log H) ≤ (Nat.card (Box (Class S b e M x) H) : ℝ) := by
  obtain ⟨u,hu,he,hp⟩ := good_word hb hx
  have hl := lots L hB hb hm hu he hp 0 0 0
  have ht := (log_nat_top (by decide : 1 < 240)).comp (log_nat_top (b:=b) hb)
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hex := exp_smaller (log b * 240) (by norm_num : (0:ℝ)<240) (by norm_num : (240:ℝ)<245)
  refine ⟨1,by norm_num,eventually_atTop.mp ?_⟩
  filter_upwards [ht.eventually hl,ht.eventually hex,ht.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop 1),eventually_ge_atTop b] with H hh h1 h2 h3 h4
  let m := Nat.log b H
  let n := Nat.log 240 m
  have hm' : 0 < m := Nat.log_pos hb h4
  have hn : 1 ≤ n := h2
  have hh' : b^(240^n) ≤ H := (Nat.pow_le_pow_right (by omega : 0 < b)
    (Nat.pow_log_le_self 240 hm'.ne')).trans (Nat.pow_log_le_self b (by omega))
  have hc := count_layer (S:=S) (e:=e) (M:=M) (x:=x) hb hh' hh
  have h5 : log H < (↑(m+1:ℕ):ℝ)*log b := by
    rw [← log_pow]
    apply log_lt_log (by exact_mod_cast (show 0 < H by omega))
    exact_mod_cast (Nat.lt_pow_succ_log_self (b:=b) hb H)
  have h6 : (↑(m+1:ℕ):ℝ) ≤ (240:ℝ)^(n+1) := by
    exact_mod_cast (show m+1 ≤ 240^(n+1) from Nat.lt_pow_succ_log_self (by decide) m)
  have hlb := Real.log_pos (show (1:ℝ)<b by exact_mod_cast (show 1<b from hb))
  rw [one_mul]
  apply (div_le_self (Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))) h3).trans
  calc
    _ ≤ (240:ℝ)^(n+1)*log b := h5.le.trans (mul_le_mul_of_nonneg_right h6 hlb.le)
    _ = log b * 240 * 1 * 240^n := by ring
    _ ≤ log b * 240 * (n:ℝ) * 240^n := by gcongr;exact_mod_cast hn
    _ ≤ (245:ℝ)^n := le_of_lt h1
    _ ≤ _ := by exact_mod_cast hc.le

end
end SDR
